(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcHookP ZcHookZaP ZcHkStmtP ZcHkStmtPW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitRaw2P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdInitRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdEndWalk1P ZdEndWalk1ZP ZdInitFailP ZdInitOkP ZdInitRstP ZdInitRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeqInitU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdReset2P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdReset2RawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitCellP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitRawHzP ZdInitRaw2HzP ZdInitLibHzP ZdInitRepHzP ZdInitRstHzP ZdInitRsHzP ZdInitModelHzP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitRawZcP ZdInitBadZcP ZdInitHookZcP ZdInitEndZcP ZdInitFailZcP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalk1U ZdEndWalk1ZU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInit2ZcHPW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).


#[local] Abbreviation HZ := 0%Z.



Ltac rqg := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R end.
Ltac rqa := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R in * end.
Ltac rq_in H := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R in H end.


Ltac hl := rqa; unfold ZdInitHookZcP.ZC_HDR in *; lia.

Lemma req_zc_small : forall i s, 0 <= i -> 0 <= s -> i * s < 2^32 -> req_zc i s = i * s.
Proof.
  intros i s I S L. unfold req_zc, ZIface.mul32, ZIface.wrap32.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. split; [nia| lia].
Qed.

Lemma zc_hdr0 : 0 <= HZ.
Proof. lia. Qed.

Lemma zc_X_img : forall a, ZcHookZaP.zc_X a -> AddrPS.img_lo <= a < AddrPS.img_hi.
Proof. intros a H. unfold ZcHookZaP.zc_X, PAEF_BLOCK in H. lia. Qed.

Lemma zcalloc_nz : bv_unsigned (Z_to_bv 64 AddrPS.f_zcalloc) <> 0.
Proof. rewrite unsigned_lit by lia. lia. Qed.

Lemma zcfree_nz : bv_unsigned (Z_to_bv 64 AddrPS.f_zcfree) <> 0.
Proof. rewrite unsigned_lit by lia. lia. Qed.


Lemma zs_zc_lens : forall (m : mem) pv j0 j1,
  rw_cells psegsS m pv [CB 64 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j1] ->
  length j0 = 64%nat /\ length j1 = 24%nat.
Proof.
  intros m pv j0 j1 [[WF _] _]. cbn in WF. tauto.
Qed.

Lemma wr_at_join_zc : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at psegsS m a n1 -> wr_at psegsS m (a + n1) n2 -> wr_at psegsS m a (n1 + n2).
Proof.
  intros m a n1 n2 N1 N2 (A0 & A1 & W1) (B0 & B1 & W2). split; [lia|]. split; [lia|]. intros i Hi.
  destruct (Z_lt_le_dec i n1) as [L|L]; [apply W1; lia|].
  replace (a + i) with (a + n1 + (i - n1)) by lia. apply W2. lia.
Qed.

Lemma wr_at_sub_zc : forall (m : mem) a n a' n', wr_at psegsS m a n -> a <= a' -> a' + n' <= a + n -> wr_at psegsS m a' n'.
Proof.
  intros m a n a' n' (A0 & A1 & W) L1 L2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W. lia.
Qed.


Lemma srep_at_HA_hz : forall za zf hdr m L HA HA' pv z ds S p, ds_gzhead ds = 0 ->
  ZdRepP.srep_at_hz za zf hdr m L HA pv z ds S p 0 -> ZdRepP.srep_at_hz za zf hdr m L HA' pv z ds S p 0.
Proof.
  intros za zf hdr m L HA HA' pv z ds S p G (ZS & PS & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj SH (conj _ R)))))). rewrite G. unfold ZRepP.gzh_addr. reflexivity.
Qed.




Lemma zc_CB_unjoin : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegsS m a [CB n1 l1; CB n2 l2] ->
  rw_cells psegsS m a [CB n1 l1] /\ rw_cells psegsS m (a + Z.of_nat n1) [CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF & B) & W).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF, B, W.
  rewrite app_nil_r in B. rewrite Nat.add_0_r in W. destruct WF as (L1 & L2 & _).
  apply (proj1 (bytes_at_app psegsS m a _ _)) in B. rewrite L1 in B. destruct B as (B1 & B2).
  pose proof W as (A0 & A1 & WA).
  split; (split; [split|]).
  - cbn [cells_wf cell_wf]. split; [exact L1 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B1.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi. apply WA. lia.
  - cbn [cells_wf cell_wf]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B2.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi.
    replace (a + Z.of_nat n1 + i) with (a + (Z.of_nat n1 + i)) by lia. apply WA. lia.
Qed.

Lemma zc_CB_join : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegsS m a [CB n1 l1] -> rw_cells psegsS m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegsS m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegsS m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

Lemma di_s1_size : forall b pv wr wb9 ml, Z.of_nat (cells_size (ZdInitRawP.di_s1 b pv wr wb9 ml)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s2_size : forall b pv wr wb9 ml W, Z.of_nat (cells_size (ZdInitRawP.di_s2 b pv wr wb9 ml W)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s3_size : forall b pv wr wb9 ml W P, Z.of_nat (cells_size (ZdInitRawP.di_s3 b pv wr wb9 ml W P)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s4_size : forall b pv wr wb9 ml W P H, Z.of_nat (cells_size (ZdInitRawP.di_s4 b pv wr wb9 ml W P H)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.




Section NbP.
  Context {rc : runConstT}.

  Definition deflateInit2_zcP_nb : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word) (junk0 junk1 : list byte),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZdStmtDP.ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZdStmtDP.ZD_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->

      rw_cells psegsS m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1] ->
      pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZdStmtDP.ZSTRM_SIZE ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZdStmtDP.ZSTRM_SIZE <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZdStmtDP.ZSTRM_SIZE <= ab)) ->
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      implM psegsS (zliftD raw_malloc raw_free req_zc G0
                     (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZdStmtDP.ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 (if ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) then Z_to_bv 64 12 else errv)] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m'
             /\ wr_at psegsS m' pv ZdStmtDP.ZSTRM_SIZE
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                             /\ (forall HA, ZdRepP.srep_def_h ZRepP.HK_ZC m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml)
                 (Z_to_bv 64 st0) (Z_to_bv 64 ZdStmtDP.P_ZLIB_VERSION_STR) (Z_to_bv 64 ZdStmtDP.ZSTRM_SIZE)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZdStmtDP.P_DEFLATEINIT2_) fc None m (seg_rom psegsS)).
End NbP.




Definition zd_errc {A : Type} (errv : word) (l : list (option A)) : word :=
  if existsb ZdInitLibP.isnone l then Z_to_bv 64 12 else errv.

Lemma zd_errc_or : forall {A : Type} (errv : word) (ow op oh ob : option A),
  zd_errc errv [ob; oh; op; ow]
  = if (ZdInitLibP.isnone ow || ZdInitLibP.isnone op || ZdInitLibP.isnone oh || ZdInitLibP.isnone ob)%bool
    then Z_to_bv 64 12 else errv.
Proof.
  intros A errv ow op oh ob. unfold zd_errc. cbn [existsb].
  destruct (ZdInitLibP.isnone ow), (ZdInitLibP.isnone op), (ZdInitLibP.isnone oh), (ZdInitLibP.isnone ob); reflexivity.
Qed.



Lemma zlog_den : forall (d : DS) (level wb ml st0 : Z), Deflate.di_bad level Z_DEFLATED wb ml st0 = false ->
  ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d)
  = (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then true
     else ZdInitModelP.anyd (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (d_alloc_n d)).
Proof.
  intros d level wb ml st0 DB. unfold ZHooksSFacts.zlog. cbv beta.
  rewrite (ZdInitModelHzP.dinit_run_r req_zc G0 (mkZCall [] 0 zstrm0) level wb ml st0 (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
  cbn [zg_log]. pose proof ZHooksSFacts.has_deny_rev as HR. unfold ZHooksSFacts.has_deny_rev_stmt in HR. rewrite HR.
  unfold ZdInitModelHzP.di_log_r, ZdInitModelP.anyd, ZdInitModelHzP.zev_of_r, ZdInitModelP.ob, ZdEndWalkU.oZF.
  set (bit := aef_bit (d_sched32 d) (sched_ext (d_cfg d))). set (n := d_alloc_n d).
  destruct (bit n); [reflexivity|].
  destruct (bit (ZdInitModelP.tk1 n)), (bit (ZdInitModelP.tk2 n)), (bit (ZdInitModelP.tk3 n)), (bit (ZdInitModelP.tk4 n));
    reflexivity.
Qed.


Lemma zlog_bad : forall (d : DS) (level wb ml st0 : Z), Deflate.di_bad level Z_DEFLATED wb ml st0 = true ->
  ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) = false.
Proof.
  intros d level wb ml st0 DB. unfold ZHooksSFacts.zlog. cbv beta. unfold Deflate.deflateInit2_m. rewrite DB. reflexivity.
Qed.



Lemma zcfix_errno_den : forall (D : DS),
  DslZlibS.zt_errno (d_t (sd_t D (DslZlibS.zt_set_errno (d_t D) DslZlibS.ENOMEM))) = DslZlibS.ENOMEM.
Proof.
  intros D. pose proof ZHooksSFacts.zt_errno_set as ZE. unfold ZHooksSFacts.zt_errno_set_stmt in ZE. exact (ZE _ _).
Qed.

Lemma zcfix_shape_den : forall (d : DS) B n1,
  sd_t (sd_alloc_n (sd_blocks d B) n1) (DslZlibS.zt_set_errno (d_t (sd_alloc_n (sd_blocks d B) n1)) DslZlibS.ENOMEM)
  = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d)
        (DslZlibS.zt_errno (d_t (sd_t (sd_alloc_n (sd_blocks d B) n1)
                                   (DslZlibS.zt_set_errno (d_t (sd_alloc_n (sd_blocks d B) n1)) DslZlibS.ENOMEM)))))) B)
      (d_alloc_n (sd_t (sd_alloc_n (sd_blocks d B) n1) (DslZlibS.zt_set_errno (d_t (sd_alloc_n (sd_blocks d B) n1)) DslZlibS.ENOMEM))).
Proof. intros d B n1. rewrite zcfix_errno_den. reflexivity. Qed.

Lemma zcfix_shape_ok : forall (d : DS) B n1,
  sd_alloc_n (sd_blocks d B) n1
  = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d) (DslZlibS.zt_errno (d_t (sd_alloc_n (sd_blocks d B) n1))))) B)
      (d_alloc_n (sd_alloc_n (sd_blocks d B) n1)).
Proof.
  intros d B n1. change (d_t (sd_alloc_n (sd_blocks d B) n1)) with (d_t d).
  pose proof ZHooksSFacts.zt_set_errno_same as ZS. unfold ZHooksSFacts.zt_set_errno_same_stmt in ZS. rewrite ZS. reflexivity.
Qed.

Local Strategy expand [dd_tick].
Section Main.
  Context {rc : runConstT}.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (OP.mkFP F fc).
  Hypothesis ZAD : ZcHookZaP.zc_zalloc_denied.
  Hypothesis ZAG : ZcHookZaP.zc_zalloc_granted.
  Hypothesis ZFR : ZcHookP.zc_zfree_raw.





  Lemma init2_zc_afterB :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (level : Z)
      (wb : Z)
      (ml : Z)
      (st0 : Z)
      (errv : word)
      (junk0 : list byte)
      (junk1 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (AEF : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d)
      (ERR : rw_cells psegsS m RERRNO [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m)
      (URO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m)
      (ST : stk psegsS m lo (bv_unsigned sp))
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 5 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (ZS : rw_cells psegsS m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1])
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PVR : rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112)
      (PVBC : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (LR : - 2 ^ 31 <= level < 2 ^ 31)
      (WR : - 2 ^ 31 <= wb < 2 ^ 31)
      (MR : - 2 ^ 31 <= ml < 2 ^ 31)
      (SR : - 2 ^ 31 <= st0 < 2 ^ 31)
      (PVB : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (JL0 : length junk0 = 64%nat)
      (JL1 : length junk1 = 24%nat)
      (RQ1 : req_zc 1 5968 = 1 * 5968)
      (DB : Deflate.di_bad level Z_DEFLATED wb ml st0 = false),
    let Q : () * DS -> PState -> machine_state -> Prop := fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegsS ((modify (fun d0 : DS => sd_alloc_n d0 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then ZdInitModelP.tk1 (d_alloc_n d) else ZdInitModelP.tk5 (d_alloc_n d)));;; ret (ZdInitModelP.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (Deflate.cs_init {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}) (d_alloc_n d) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0)) pr.2) s' (fun (r : option deflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 5 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 (if (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then true else ZdInitModelP.anyd (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (d_alloc_n d)) then Z_to_bv 64 12 else errv)] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m' /\ wr_at psegsS m' pv 112 /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31 /\ match os with | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds) /\ (forall HA : Z -> option Z, ZdRepP.srep_def_h ZRepP.HK_ZC m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds) /\ ds_gzhead ds = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms' in
    forall (LO0 : 0 <= lo)
      (NHX : forall a : Z, pv <= a < pv + 112 -> ~ ZcHookZaP.zc_X a)
      (PVA : id (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (PVI : pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)
      (PVAB : pv + 112 <= ab)
      (MLR : 1 <= ml <= 9)
      (STR : 0 <= st0 <= 4)
      (DLR : 0 <= Deflate.di_level level <= 9)
      (DWR : 8 <= Deflate.di_wb wb <= 15)
      (W15 : -15 <= wb)
      (W8 : Deflate.di_wb wb = 8 -> Deflate.di_wrap wb = 1)
      (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      (m1 : mem)
      (t1' : word)
      (a3' : word)
      (a7' : word)
      (MI1 : mem_inv psegsS m1)
      (ST1 : stk psegsS m1 lo (bv_unsigned sp + -80))
      (MU1 : munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM1 : wmono psegsS m m1)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m1 d)
      (ERR1 : rw_cells psegsS m1 RERRNO [C4 errv])
      (AUX1 : rauxv_ok m1 ab)
      (HP1 : RHEAP st (LB ++ LBL) m1)
      (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m1)
      (B0 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (q0 : bptr)
      (st2 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (FRa : bvmap 5 word)
      (fca : bv 32)
      (m2 : mem)
      (A0 : Z)
      (b0 : byte)
      (b1 : byte)
      (b2 : byte)
      (b3 : byte)
      (b4 : byte)
      (b5 : byte)
      (b6 : byte)
      (b7 : byte)
      (bodyT : list byte)
      (FRM2 : frm0 fca)
      (SO2 : ps_so st2 = ps_so st)
      (S : Z)
      (ES : S = A0 + 0)
      (MI2 : mem_inv psegsS m2)
      (ST2 : stk psegsS m2 lo (bv_unsigned sp - 80))
      (RA1 : 0 < A0)
      (RA2 : A0 mod 16 = 0)
      (RA3 : 0 <= 1 * 5968)
      (RA4 : A0 + 1 * 5968 <= ATOP)
      (RA5 : id (A0 + 1 * 5968 <= AddrPS.img_lo \/ AddrPS.img_hi <= A0))
      (PVS0 : id (pv + 112 <= S \/ S + 5968 <= pv))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (mz : mem)
      (body0 : list byte)
      (LEN0 : length body0 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D5 (Decimal.D9 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (HZ56 : init_u64 (ZdInitCellP.bor body0) 56 0 = 0)
      (SS0 : init_u32 (ZdInitCellP.bor body0) 172 0 = 0)
      (m3 : mem)
      (a4z' : word)
      (a5z' : word)
      (MI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 lo (bv_unsigned sp + -80))
      (FR3 : rw_cells psegsS m3 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS3 : rw_cells psegsS m3 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S))
      (DS3 : rw_cells psegsS m3 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml))
      (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (ERR3 : rw_cells psegsS m3 RERRNO [C4 errv])
      (AUX3 : rauxv_ok m3 ab)
      (HP3 : RHEAP st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m3)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m3),
    let n : Z := d_alloc_n d in
    let BIT : Z -> bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
    let WS : Z := 1 ≪ Deflate.di_wb9 wb in
    let HS : Z := 1 ≪ (ml + 7) in
    let LBS : Z := 1 ≪ (ml + 6) in
    let d1 : DS := ZdInitHookZcP.d_grant d n q0 (req_zc 1 5968) in
    let TL : list zev := if ZdInitModelP.anyd BIT n then ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)] else [] in
    forall (WS0 : 0 < WS)
      (WS15 : WS <= 2 ^ 15)
      (HS0 : 0 < HS)
      (HS16 : HS <= 2 ^ 16)
      (LBS0 : 0 < LBS)
      (LBS15 : LBS <= 2 ^ 15)
      (RQW : req_zc WS 2 = WS * 2)
      (RQH : req_zc HS 2 = HS * 2)
      (RQB : req_zc LBS 4 = LBS * 4),
    forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word), BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op -> BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob -> frm0 fc5 -> RHEAP st5 (ZdInitLibP.oblkI ob (req_zc LBS 4) ++ ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 -> ps_so st5 = ps_so st -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) -> mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 (zd_errc errv [ob; oh; op; ow])] -> rauxv_ok m5 ab -> rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) -> rw_cells psegsS m5 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S) -> rw_cells psegsS m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op) (ZdInitLibHzP.oval_hz 0 oh)) -> ZdInitLibHzP.obody_hz 0 m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 op (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 ob (Z.to_nat (LBS * 4)) -> rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m5 -> implM psegsS (replayD raw_malloc raw_free TL (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2)) (ZdInitModelP.tk4 n) ob (req_zc LBS 4))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 ob)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegsS)).
  Proof using rc CK ZFR.
    exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInit2ZcHPW.init2_zc_afterB rc CK ZFR).
  Qed.




  Lemma init2_zc_afterH :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (level : Z)
      (wb : Z)
      (ml : Z)
      (st0 : Z)
      (errv : word)
      (junk0 : list byte)
      (junk1 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (AEF : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d)
      (ERR : rw_cells psegsS m RERRNO [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m)
      (URO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m)
      (ST : stk psegsS m lo (bv_unsigned sp))
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 5 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (ZS : rw_cells psegsS m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1])
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PVR : rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112)
      (PVBC : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (LR : - 2 ^ 31 <= level < 2 ^ 31)
      (WR : - 2 ^ 31 <= wb < 2 ^ 31)
      (MR : - 2 ^ 31 <= ml < 2 ^ 31)
      (SR : - 2 ^ 31 <= st0 < 2 ^ 31)
      (PVB : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (JL0 : length junk0 = 64%nat)
      (JL1 : length junk1 = 24%nat)
      (RQ1 : req_zc 1 5968 = 1 * 5968)
      (DB : Deflate.di_bad level Z_DEFLATED wb ml st0 = false),
    let Q : () * DS -> PState -> machine_state -> Prop := fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegsS ((modify (fun d0 : DS => sd_alloc_n d0 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then ZdInitModelP.tk1 (d_alloc_n d) else ZdInitModelP.tk5 (d_alloc_n d)));;; ret (ZdInitModelP.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (Deflate.cs_init {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}) (d_alloc_n d) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0)) pr.2) s' (fun (r : option deflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 5 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 (if (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then true else ZdInitModelP.anyd (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (d_alloc_n d)) then Z_to_bv 64 12 else errv)] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m' /\ wr_at psegsS m' pv 112 /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31 /\ match os with | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds) /\ (forall HA : Z -> option Z, ZdRepP.srep_def_h ZRepP.HK_ZC m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds) /\ ds_gzhead ds = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms' in
    forall (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (LO0 : 0 <= lo)
      (NHX : forall a : Z, pv <= a < pv + 112 -> ~ ZcHookZaP.zc_X a)
      (PVA : id (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (PVI : pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)
      (PVAB : pv + 112 <= ab)
      (MLR : 1 <= ml <= 9)
      (STR : 0 <= st0 <= 4)
      (DLR : 0 <= Deflate.di_level level <= 9)
      (DWR : 8 <= Deflate.di_wb wb <= 15)
      (W15 : -15 <= wb)
      (W8 : Deflate.di_wb wb = 8 -> Deflate.di_wrap wb = 1)
      (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      (m1 : mem)
      (t1' : word)
      (a3' : word)
      (a7' : word)
      (MI1 : mem_inv psegsS m1)
      (ST1 : stk psegsS m1 lo (bv_unsigned sp + -80))
      (MU1 : munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM1 : wmono psegsS m m1)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m1 d)
      (ERR1 : rw_cells psegsS m1 RERRNO [C4 errv])
      (AUX1 : rauxv_ok m1 ab)
      (HP1 : RHEAP st (LB ++ LBL) m1)
      (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m1)
      (B0 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (q0 : bptr)
      (st2 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (FRa : bvmap 5 word)
      (fca : bv 32)
      (m2 : mem)
      (A0 : Z)
      (b0 : byte)
      (b1 : byte)
      (b2 : byte)
      (b3 : byte)
      (b4 : byte)
      (b5 : byte)
      (b6 : byte)
      (b7 : byte)
      (bodyT : list byte)
      (FRM2 : frm0 fca)
      (SO2 : ps_so st2 = ps_so st)
      (S : Z)
      (ES : S = A0 + 0)
      (MI2 : mem_inv psegsS m2)
      (ST2 : stk psegsS m2 lo (bv_unsigned sp - 80))
      (RA1 : 0 < A0)
      (RA2 : A0 mod 16 = 0)
      (RA3 : 0 <= 1 * 5968)
      (RA4 : A0 + 1 * 5968 <= ATOP)
      (RA5 : id (A0 + 1 * 5968 <= AddrPS.img_lo \/ AddrPS.img_hi <= A0))
      (PVS0 : id (pv + 112 <= S \/ S + 5968 <= pv))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (mz : mem)
      (body0 : list byte)
      (LEN0 : length body0 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D5 (Decimal.D9 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (HZ56 : init_u64 (ZdInitCellP.bor body0) 56 0 = 0)
      (SS0 : init_u32 (ZdInitCellP.bor body0) 172 0 = 0)
      (m3 : mem)
      (a4z' : word)
      (a5z' : word)
      (MI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 lo (bv_unsigned sp + -80))
      (FR3 : rw_cells psegsS m3 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS3 : rw_cells psegsS m3 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S))
      (DS3 : rw_cells psegsS m3 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml))
      (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (ERR3 : rw_cells psegsS m3 RERRNO [C4 errv])
      (AUX3 : rauxv_ok m3 ab)
      (HP3 : RHEAP st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m3)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m3),
    let n : Z := d_alloc_n d in
    let BIT : Z -> bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
    let WS : Z := 1 ≪ Deflate.di_wb9 wb in
    let HS : Z := 1 ≪ (ml + 7) in
    let LBS : Z := 1 ≪ (ml + 6) in
    let d1 : DS := ZdInitHookZcP.d_grant d n q0 (req_zc 1 5968) in
    let TL : list zev := if ZdInitModelP.anyd BIT n then ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)] else [] in
    forall (WS0 : 0 < WS)
      (WS15 : WS <= 2 ^ 15)
      (HS0 : 0 < HS)
      (HS16 : HS <= 2 ^ 16)
      (LBS0 : 0 < LBS)
      (LBS15 : LBS <= 2 ^ 15)
      (RQW : req_zc WS 2 = WS * 2)
      (RQH : req_zc HS 2 = HS * 2)
      (RQB : req_zc LBS 4 = LBS * 4)
      (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word), BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op -> BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob -> frm0 fc5 -> RHEAP st5 (ZdInitLibP.oblkI ob (req_zc LBS 4) ++ ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 -> ps_so st5 = ps_so st -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) -> mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 (zd_errc errv [ob; oh; op; ow])] -> rauxv_ok m5 ab -> rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) -> rw_cells psegsS m5 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S) -> rw_cells psegsS m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op) (ZdInitLibHzP.oval_hz 0 oh)) -> ZdInitLibHzP.obody_hz 0 m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 op (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 ob (Z.to_nat (LBS * 4)) -> rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m5 -> implM psegsS (replayD raw_malloc raw_free TL (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2)) (ZdInitModelP.tk4 n) ob (req_zc LBS 4))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 ob)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegsS)))
      (ow : option (bptr * Z * list byte))
      (op : option (bptr * Z * list byte))
      (oh : option (bptr * Z * list byte))
      (st4 : PState)
      (m4 : mem)
      (FR4 : bvmap 5 word)
      (fc4 : bv 32)
      (t0c : word)
      (t1c : word)
      (t2c : word)
      (a1c : word)
      (a2c : word)
      (a3c : word)
      (a4c : word)
      (a5c : word)
      (a6c : word)
      (a7c : word)
      (t3c : word)
      (t4c : word)
      (t5c : word)
      (t6c : word)
      (BW : BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow)
      (BP : BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op)
      (BH : BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh)
      (FRM4 : frm0 fc4)
      (HP4 : RHEAP st4 (ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4)
      (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m st4)) <> Malloc.BrkUntried)
      (SO4 : ps_so st4 = ps_so st)
      (AEF4 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick (dd_tick (dd_tick d)))))
      (MI4 : mem_inv psegsS m4)
      (ST4 : stk psegsS m4 lo (bv_unsigned sp - 80))
      (ERR4 : rw_cells psegsS m4 RERRNO [C4 (zd_errc errv [oh; op; ow])])
      (AUX4 : rauxv_ok m4 ab)
      (FRa4 : rw_cells psegsS m4 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS4 : rw_cells psegsS m4 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S))
      (DS4 : rw_cells psegsS m4 S (ZdInitRawP.di_s3 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op)))
      (OBW4 : ZdInitLibHzP.obody_hz 0 m4 ow (Z.to_nat (WS * 2)))
      (OBP4 : ZdInitLibHzP.obody_hz 0 m4 op (Z.to_nat (WS * 2)))
      (OBH4 : ZdInitLibHzP.obody_hz 0 m4 oh (Z.to_nat (HS * 2)))
      (RP4 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m4),
    implM psegsS (replayD raw_malloc raw_free (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL) (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))) st4 Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 oh)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR4 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) fc4 None m4 (seg_rom psegsS)).
  Proof using rc ZAD ZAG.
    exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInit2ZcHPW.init2_zc_afterH rc ZAD ZAG).
  Qed.




  Lemma init2_zc_afterP :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (level : Z)
      (wb : Z)
      (ml : Z)
      (st0 : Z)
      (errv : word)
      (junk0 : list byte)
      (junk1 : list byte)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (AEF : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d)
      (ERR : rw_cells psegsS m RERRNO [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m)
      (URO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m)
      (ST : stk psegsS m lo (bv_unsigned sp))
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 5 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (ZS : rw_cells psegsS m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1])
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PVR : rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112)
      (PVBC : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (LR : - 2 ^ 31 <= level < 2 ^ 31)
      (WR : - 2 ^ 31 <= wb < 2 ^ 31)
      (MR : - 2 ^ 31 <= ml < 2 ^ 31)
      (SR : - 2 ^ 31 <= st0 < 2 ^ 31)
      (PVB : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab))
      (JL0 : length junk0 = 64%nat)
      (JL1 : length junk1 = 24%nat)
      (RQ1 : req_zc 1 5968 = 1 * 5968)
      (DB : Deflate.di_bad level Z_DEFLATED wb ml st0 = false),
    let Q : () * DS -> PState -> machine_state -> Prop := fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegsS ((modify (fun d0 : DS => sd_alloc_n d0 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then ZdInitModelP.tk1 (d_alloc_n d) else ZdInitModelP.tk5 (d_alloc_n d)));;; ret (ZdInitModelP.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (Deflate.cs_init {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}) (d_alloc_n d) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0)) pr.2) s' (fun (r : option deflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 5 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 (if (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then true else ZdInitModelP.anyd (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (d_alloc_n d)) then Z_to_bv 64 12 else errv)] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m' /\ wr_at psegsS m' pv 112 /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31 /\ match os with | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds) /\ (forall HA : Z -> option Z, ZdRepP.srep_def_h ZRepP.HK_ZC m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds) /\ ds_gzhead ds = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] end) ms' in
    forall (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (LO0 : 0 <= lo)
      (NHX : forall a : Z, pv <= a < pv + 112 -> ~ ZcHookZaP.zc_X a)
      (PVA : id (pv + 112 <= ATOP \/ bv_unsigned sp <= pv))
      (PVI : pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)
      (PVAB : pv + 112 <= ab)
      (MLR : 1 <= ml <= 9)
      (STR : 0 <= st0 <= 4)
      (DLR : 0 <= Deflate.di_level level <= 9)
      (DWR : 8 <= Deflate.di_wb wb <= 15)
      (W15 : -15 <= wb)
      (W8 : Deflate.di_wb wb = 8 -> Deflate.di_wrap wb = 1)
      (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      (m1 : mem)
      (t1' : word)
      (a3' : word)
      (a7' : word)
      (MI1 : mem_inv psegsS m1)
      (ST1 : stk psegsS m1 lo (bv_unsigned sp + -80))
      (MU1 : munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1)
      (WM1 : wmono psegsS m m1)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m1 d)
      (ERR1 : rw_cells psegsS m1 RERRNO [C4 errv])
      (AUX1 : rauxv_ok m1 ab)
      (HP1 : RHEAP st (LB ++ LBL) m1)
      (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m1)
      (B0 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (q0 : bptr)
      (st2 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (FRa : bvmap 5 word)
      (fca : bv 32)
      (m2 : mem)
      (A0 : Z)
      (b0 : byte)
      (b1 : byte)
      (b2 : byte)
      (b3 : byte)
      (b4 : byte)
      (b5 : byte)
      (b6 : byte)
      (b7 : byte)
      (bodyT : list byte)
      (FRM2 : frm0 fca)
      (SO2 : ps_so st2 = ps_so st)
      (S : Z)
      (ES : S = A0 + 0)
      (MI2 : mem_inv psegsS m2)
      (ST2 : stk psegsS m2 lo (bv_unsigned sp - 80))
      (RA1 : 0 < A0)
      (RA2 : A0 mod 16 = 0)
      (RA3 : 0 <= 1 * 5968)
      (RA4 : A0 + 1 * 5968 <= ATOP)
      (RA5 : id (A0 + 1 * 5968 <= AddrPS.img_lo \/ AddrPS.img_hi <= A0))
      (PVS0 : id (pv + 112 <= S \/ S + 5968 <= pv))
      (t0z : word)
      (t1z : word)
      (t2z : word)
      (a1z : word)
      (a2z : word)
      (a3z : word)
      (a4z : word)
      (a5z : word)
      (a6z : word)
      (a7z : word)
      (t3z : word)
      (t4z : word)
      (t5z : word)
      (t6z : word)
      (mz : mem)
      (body0 : list byte)
      (LEN0 : length body0 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D5 (Decimal.D9 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (HZ56 : init_u64 (ZdInitCellP.bor body0) 56 0 = 0)
      (SS0 : init_u32 (ZdInitCellP.bor body0) 172 0 = 0)
      (m3 : mem)
      (a4z' : word)
      (a5z' : word)
      (MI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 lo (bv_unsigned sp + -80))
      (FR3 : rw_cells psegsS m3 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS3 : rw_cells psegsS m3 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S))
      (DS3 : rw_cells psegsS m3 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml))
      (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (ERR3 : rw_cells psegsS m3 RERRNO [C4 errv])
      (AUX3 : rauxv_ok m3 ab)
      (HP3 : RHEAP st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m3)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m3),
    let n : Z := d_alloc_n d in
    let BIT : Z -> bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
    let WS : Z := 1 ≪ Deflate.di_wb9 wb in
    let HS : Z := 1 ≪ (ml + 7) in
    let LBS : Z := 1 ≪ (ml + 6) in
    let d1 : DS := ZdInitHookZcP.d_grant d n q0 (req_zc 1 5968) in
    let TL : list zev := if ZdInitModelP.anyd BIT n then ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)] else [] in
    forall (WS0 : 0 < WS)
      (WS15 : WS <= 2 ^ 15)
      (HS0 : 0 < HS)
      (HS16 : HS <= 2 ^ 16)
      (LBS0 : 0 < LBS)
      (LBS15 : LBS <= 2 ^ 15)
      (RQW : req_zc WS 2 = WS * 2)
      (RQH : req_zc HS 2 = HS * 2)
      (RQB : req_zc LBS 4 = LBS * 4)
      (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word), BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op -> BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob -> frm0 fc5 -> RHEAP st5 (ZdInitLibP.oblkI ob (req_zc LBS 4) ++ ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 -> ps_so st5 = ps_so st -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) -> mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 (zd_errc errv [ob; oh; op; ow])] -> rauxv_ok m5 ab -> rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) -> rw_cells psegsS m5 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S) -> rw_cells psegsS m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op) (ZdInitLibHzP.oval_hz 0 oh)) -> ZdInitLibHzP.obody_hz 0 m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 op (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 ob (Z.to_nat (LBS * 4)) -> rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m5 -> implM psegsS (replayD raw_malloc raw_free TL (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2)) (ZdInitModelP.tk4 n) ob (req_zc LBS 4))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 ob)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegsS)))
      (AFTER_H : forall (ow op oh : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word), BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op -> BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> frm0 fc5 -> RHEAP st5 (ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 -> Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried -> ps_so st5 = ps_so st -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick d)))) -> mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 (zd_errc errv [oh; op; ow])] -> rauxv_ok m5 ab -> rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) -> rw_cells psegsS m5 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S) -> rw_cells psegsS m5 S (ZdInitRawP.di_s3 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow) (ZdInitLibHzP.oval_hz 0 op)) -> ZdInitLibHzP.obody_hz 0 m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 op (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz 0 m5 oh (Z.to_nat (HS * 2)) -> rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m5 -> implM psegsS (replayD raw_malloc raw_free (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL) (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 oh)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) fc5 None m5 (seg_rom psegsS)))
      (ow : option (bptr * Z * list byte))
      (op : option (bptr * Z * list byte))
      (st4 : PState)
      (m4 : mem)
      (FR4 : bvmap 5 word)
      (fc4 : bv 32)
      (t0c : word)
      (t1c : word)
      (t2c : word)
      (a1c : word)
      (a2c : word)
      (a3c : word)
      (a4c : word)
      (a5c : word)
      (a6c : word)
      (a7c : word)
      (t3c : word)
      (t4c : word)
      (t5c : word)
      (t6c : word)
      (BW : BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow)
      (BP : BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op)
      (FRM4 : frm0 fc4)
      (HP4 : RHEAP st4 (ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4)
      (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m st4)) <> Malloc.BrkUntried)
      (SO4 : ps_so st4 = ps_so st)
      (AEF4 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick (dd_tick d))))
      (MI4 : mem_inv psegsS m4)
      (ST4 : stk psegsS m4 lo (bv_unsigned sp - 80))
      (ERR4 : rw_cells psegsS m4 RERRNO [C4 (zd_errc errv [op; ow])])
      (AUX4 : rauxv_ok m4 ab)
      (FRa4 : rw_cells psegsS m4 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7))
      (ZS4 : rw_cells psegsS m4 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S))
      (DS4 : rw_cells psegsS m4 S (ZdInitRawP.di_s2 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz 0 ow)))
      (OBW4 : ZdInitLibHzP.obody_hz 0 m4 ow (Z.to_nat (WS * 2)))
      (OBP4 : ZdInitLibHzP.obody_hz 0 m4 op (Z.to_nat (WS * 2)))
      (RP4 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m4),
    implM psegsS (replayD raw_malloc raw_free (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HS 2 :: ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL) (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2)) (ZdInitModelP.tk2 n) op (req_zc WS 2))) st4 Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz 0 op)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml) s8 s9 s10 s11 t3c t4c t5c t6c) FR4 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) fc4 None m4 (seg_rom psegsS)).
  Proof using rc ZAD ZAG.
    exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInit2ZcHPW.init2_zc_afterP rc ZAD ZAG).
  Qed.


  Theorem init2_zc_ok_nb : deflateInit2_zcP_nb.
  Proof using rc CK ZAD ZAG ZFR.
    unfold deflateInit2_zcP_nb.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0
      errv junk0 junk1 HP LBL0 AEF ERR BRK0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR.
    unfold ZdStmtDP.ZD_STACK_P, ZdStmtDP.ZD_TICKS, ZdStmtDP.ZSTRM_SIZE in *.

    assert (PVB : (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b)
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab))
      by (destruct PVBC as [(b & Hb & B1 & B2)|(F1 & F2)];
          [left; exists b; split; [exact Hb| lia]| right; lia]).
    match type of PVBC with ?T => change (id T) in PVBC end. match type of PVB with ?T => change (id T) in PVB end.

    destruct (zs_zc_lens m pv junk0 junk1 ZS) as (JL0 & JL1).

    assert (RQ1 : req_zc 1 5968 = 1 * 5968) by (vm_compute; reflexivity).


    destruct (Deflate.di_bad level Z_DEFLATED wb ml st0) eqn:DB.
    {
      rewrite (zlog_bad d level wb ml st0 DB).
      unfold zliftD. apply implM_getD'.
      assert (RUN : Deflate.deflateInit2_m (hooksD req_zc G0) (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0
                      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                    = Prog.MRet ((None, zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) Z_STREAM_ERROR),
                                 mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        by (unfold Deflate.deflateInit2_m; rewrite DB; reflexivity).
      rewrite RUN. cbn [zg_log zg_tick rev]. apply implMD_bind_cps.
      destruct (ZdInitLibHzP.pv_place_hz ZcHookZaP.zc_X zc_X_img st (LB ++ LBL) m pv 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PVB)
        as (NHX & PVA & PVI & PVAB).
      pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
      cbn [replayD].
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdInitBadZcP.init2_bad_zc m FR fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
                  level wb ml st0 junk0 junk1); [exact MI| exact ST| lia| exact ZS| exact PV0| lia| exact PV8|
                                    | exact PVI| lia| exact LR| exact WR| exact MR| exact SR| exact DB].
        lia. }
      intros ms1 (m1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & E1 & MI1 & ST1 & ZS1 & MU1 & WM1).
      subst ms1. apply evt_done. apply implMD_ret. apply evt_done.
      unfold Q. cbv beta. cbn [fst snd]. apply implM_modify_ret'. apply evt_done. cbv beta iota zeta.
      destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
      { constructor; [left; cbn [fst snd]; lia|].
        constructor; [|constructor; [|constructor]];
          (destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
            split; [rewrite in_app_iff in Hb; rewrite ?in_app_iff; tauto| lia]| left; cbn [fst snd]; lia]). }
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM|].
      split; [apply ZiCopyWalkPLem.sd_alloc_n_self0|].
      split; [rewrite d_alloc_n_sd; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP1|].
      split; [reflexivity|].
      split; [exact AEF1|].
      split; [exact MI1|]. split; [exact ST1|]. split; [exact ERR1|]. split; [exact AUX1|].
      split.
      { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
        constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtPW.zdcXW, ZcHkStmtPW.gzdi_win, ZdStmtDP.ZSTRM_SIZE; left; lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtPW.zdcXW, ZcHkStmtPW.gzdi_win, ZdStmtDP.ZSTRM_SIZE; left; lia| constructor]. }

      split; [eapply rw_cells_wr_at; [exact ZS1| unfold ZdInitRawHzP.zs_msg0_hz; simpl_sizes; lia]|].
      split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR; lia|].
      split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [reflexivity| reflexivity]. }
    rewrite (zlog_den d level wb ml st0 DB).
    unfold zliftD. apply implM_getD'.
    rewrite (ZdInitModelHzP.dinit_run_r req_zc G0 (mkZCall [] 0 zstrm0) level wb ml st0 (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
    cbn [zg_log zg_tick]. rewrite rev_involutive, ZdInitModelHzP.di_log_cons_r.
    apply implMD_bind_cps.
    match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (proj1 ST) as LO0.
    destruct (ZdInitLibHzP.pv_place_hz ZcHookZaP.zc_X zc_X_img st (LB ++ LBL) m pv 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PVB)
      as (NHX & PVA & PVI & PVAB).
    match type of PVA with ?T => change (id T) in PVA end.
    destruct (ZdInitRawU.di_ok_facts _ _ _ _ DB) as (MLR & STR & DLR & DWR & W15 & W8).
    assert (WB9 : 9 <= Deflate.di_wb9 wb <= 15) by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).

    apply implM_prefix'.
    eapply (ZdInitRawZcP.init2_seg0_zc _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
              level wb ml st0 junk0 junk1 MI ST ltac:(lia) ZS PV0 ltac:(lia) PV8 ltac:(unfold id in PVA; lia) PVI
              ltac:(lia) LR WR MR SR DB).
    intros m1 t1' a3' a7' MI1 ST1 FR1 ZS1 MU1 WM1.
    zstep.
    apply evt_done.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; lia).
    destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
    { constructor; [left; cbn [fst snd]; lia|].
      constructor; [|constructor; [|constructor]];
        (destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
          [right; exists b; cbn [fst snd]; split; [exact Hb| lia]| left; cbn [fst snd]; lia]). }
    assert (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m1).
    { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
      constructor; [right; cbn [fst snd]; split; lia|].
      constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtPW.zdcXW, ZcHkStmtPW.gzdi_win, ZdStmtDP.ZSTRM_SIZE; left; lia|].
      constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtPW.zdcXW, ZcHkStmtPW.gzdi_win, ZdStmtDP.ZSTRM_SIZE; left; lia| constructor]. }
    assert (MSG1 : rw_cells psegsS m1 (pv + 48) [C8 (Z_to_bv 64 0)]) by (apply (ZdInitLibHzP.zs_msg0_msg_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1); [exact ZS1| lia]).

    eapply (ZdInitHookZcP.di_za ZAD ZAG) with (d := d) (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv).
    { unfold hook_preR. rewrite USP.
      split; [exact HP1|]. split; [exact AEF1|]. split; [exact ERR1|]. split; [exact AUX1|]. split; [exact MI1|].
      split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST1|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    { exact BRK0. }
    { reflexivity. }
    { lia. }
    { lia. }
    { lia. }
    -
      intros B0 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 FRM2 HP2 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbn [replayD]. rewrite USP in RP2, ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))))
        with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia. }
      assert (MSG2 : rw_cells psegsS m2 (pv + 48) [C8 (Z_to_bv 64 0)]).
      { eapply rpres_rw_cells; [exact RP2| exact MSG1| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; simpl_sizes; split; [exact Hb| lia]| left; lia].
        - simpl_sizes. intros a Ha. apply NHX. lia. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdInitRawP.init2_seg1_null m2 FRa fca) with (sp := sp) (lo := lo); [| lia| exact FR2].
        replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST2 by lia. exact ST2. }
      intros ms3 (E3 & ST3). subst ms3. apply evt_done.
      apply implMD_ret. apply evt_done. unfold Q. cbv beta. cbn [fst snd].
      apply implM_modify_ret'. apply evt_done.
      unfold ZdInitModelP.di_res. rewrite B0. cbv beta iota zeta.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM2|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; unfold ZdInitModelP.tk1; rewrite m32_small by lia; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP2|].
      split; [reflexivity|].
      split; [exact AEF2|].
      split; [exact MI2|]. split; [exact ST3|]. split; [exact ERR2|]. split; [exact AUX2|].
      split.
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }

      split.
      { eapply rpres_wr_at; [exact RP2| eapply rw_cells_wr_at; [exact ZS1| unfold ZdInitRawHzP.zs_msg0_hz; simpl_sizes; lia]| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; right; exists b; split; [exact Hb| lia]| left; lia].
        - intros a Ha. apply NHX. lia. }
      split; [vm_compute; split; congruence|].
      split; [intros Ezr; vm_compute in Ezr; discriminate Ezr|]. split; [reflexivity| reflexivity].
    -
      intros B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 bodyG
        FRM2 HP2 BRK2 SO2 BODY0 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbv iota. unfold ZdInitModelHzP.di_rest_r. cbn [app].
      rewrite USP in RP2, ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))))
        with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      unfold ZdInitHookZcP.ZC_HDR in *.
      remember (A0 + 0) as S eqn:ES.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q0, A0, req_zc 1 5968) HP2 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. rewrite ?RQ1 in RA3, RA4, RA5.

      match type of RA5 with ?T => change (id T) in RA5 end.
      assert (PVS0 : pv + 112 <= S \/ S + 5968 <= pv).
      { destruct PVB as [(bv & Hbv & B1 & B2)|(PF1 & PF2)];
          [| right; clear - ES RA4 PF1 ATL LOSP; rqa; lia].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND2. cbn [map] in ND2.
        inversion ND2 as [|? ? NIN ND2']; subst.
        assert (NE : blk_id (q0, A0, req_zc 1 5968) <> blk_id bv).
        { intros E. apply NIN. cbn [blk_id fst] in E |- *. rewrite E. apply in_map. exact Hbv. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP2 (or_introl eq_refl) (or_intror Hbv) NE) as [D|D];
          cbn [blk_addr blk_size fst snd] in D; rqa; lia. }
      match type of PVS0 with ?T => change (id T) in PVS0 end.
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia. }
      assert (ZS2 : rw_cells psegsS m2 pv (ZdInitRawHzP.zs_msg0_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1)).
      { eapply rpres_rw_cells; [exact RP2| exact ZS1| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; unfold ZdInitRawHzP.zs_msg0_hz; simpl_sizes; split; [exact Hb| lia]| left; lia].
        - unfold ZdInitRawHzP.zs_msg0_hz. simpl_sizes. intros a Ha. apply NHX. lia. }
      assert (RP2' : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m2).
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }



      assert (LENG : length bodyG = 5968%nat) by (destruct BODY0 as [[[L0 _] _] _]; exact L0).
      destruct bodyG as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 bodyT]]]]]]]];
        try (exfalso; apply (f_equal (fun n => Nat.leb 100 n)) in LENG; vm_compute in LENG; discriminate LENG).
      assert (LENT : length bodyT = 5960%nat)
        by (apply (proj1 (Nat.add_cancel_l (length bodyT) 5960 8)); exact LENG).
      assert (B2 : rw_cells psegsS m2 S [CB 8 [b0; b1; b2; b3; b4; b5; b6; b7]; CB 5960 bodyT]).
      { eapply InitMem.rw_cells_recast; [exact BODY0| | |].
        - cbn [cells_wf cell_wf]. split; [reflexivity|]. split; [exact LENT | exact I].
        - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
        - reflexivity. }
      destruct (zc_CB_unjoin m2 S _ _ _ _ B2) as (BH & BT).
      apply implM_prefix'.
      eapply (ZdInitRawP.init2_seg1a _ m2 FRa fca) with (pv := pv) (S := S) (w := Deflate.di_wb wb)
        (wb9 := Deflate.di_wb9 wb); [lia| lia| lia| reflexivity|].
      assert (HCB : rw_cells psegsS m2 (bv_unsigned (Z_to_bv 64 (S + 8))) [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 5960))) bodyT])
        by (rewrite !unsigned_lit by lia; exact BT).
      eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_memset.memset_spec; [exact HCB | exact MI2] |].
      intros msz (t0z & t1z & t2z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & mz
                  & Ez & MUz & WMz & MIz & CBz).
      subst msz. rewrite !unsigned_lit in MUz, CBz by lia. change (0 mod 256) with 0 in CBz.
      rewrite ret_pc_even by (first [lia | reflexivity]).
      pose proof (rw_cells_transport psegsS _ m2 mz _ _ BH MUz WMz
                    ltac:(cbn [disjoint_from]; simpl_sizes; split; [lia | exact I])) as BHz.
      assert (BZ : rw_cells psegsS mz S [CB 5968 ([b0; b1; b2; b3; b4; b5; b6; b7] ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960))]).
      { eapply InitMem.rw_cells_recast; [exact (zc_CB_join mz S 8 (Z.to_nat 5960) _ _ BHz CBz)| | |].
        - cbn [cells_wf cell_wf]. split; [rewrite length_app, repeat_length; reflexivity | exact I].
        - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
        - reflexivity. }
      remember ([b0; b1; b2; b3; b4; b5; b6; b7] ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)) as body0 eqn:EB0 in *.
      assert (LEN0 : length body0 = 5968%nat) by (rewrite EB0, length_app, repeat_length; reflexivity).
      assert (HZ56 : ZIface.init_u64 (ZdInitCellP.bor body0) 56 0 = 0) by (rewrite EB0; vm_compute; reflexivity).
      assert (SS0 : ZIface.init_u32 (ZdInitCellP.bor body0) 172 0 = 0) by (rewrite EB0; vm_compute; reflexivity).
      assert (DSz : rw_cells psegsS mz S (ZdInitRawP.di_pieces body0))
        by (apply ZdInitRawP.di_pieces_split; [exact LEN0| exact BZ]).
      pose proof (rw_cells_transport psegsS _ m2 mz _ _ FR2 MUz WMz
                    ltac:(cbn [disjoint_from]; unfold ZdInitRawP.di_frame; simpl_sizes; repeat split; lia)) as FRz.
      pose proof (rw_cells_transport psegsS _ m2 mz _ _ ZS2 MUz WMz
                    ltac:(cbn [disjoint_from]; unfold ZdInitRawHzP.zs_msg0_hz; simpl_sizes; unfold id in PVS0;
                          repeat split; lia)) as ZSz.
      assert (STz : stk psegsS mz lo (bv_unsigned sp + -80)).
      { eapply stk_transport_disjoint;
          [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST2 | exact MUz | exact WMz |].
        cbn [disjoint_from]. repeat split; lia. }

      eapply (ZdInitRawHzP.init2_seg1b_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 _ mz FRa fca) with (sp := sp) (lo := lo) (pv := pv) (S := S);
        [exact MIz| exact STz| clear - LOSP; lia| exact FRz
        | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia
        | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia
        | clear - ES RA4 ATL; lia| exact ZSz| exact DSz
        | clear - MLR; lia| exact WB9| ].
      intros m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 MU3' WM3'.
      zstep.
      apply evt_done.

      assert (MU3 : munch [(pv + 56, pv + 64); (S, S + 5968)] m2 m3).
      { apply (munch_trans _ m2 mz m3); [| exact MU3'].
        eapply munch_weaken; [|exact MUz]. intros x Hx. cbn [outside] in Hx |- *. repeat split; lia. }
      pose proof (wmono_trans psegsS m2 mz m3 WMz WM3') as WM3.
      clear EB0 MU3' WM3' MUz WMz MIz STz FRz ZSz DSz CBz HCB BZ BHz BH BT B2 LENG LENT.
      clear FR1 ZS1 MSG1 RP2 BODY0.

      destruct (ZdInitLibP.keep_lib st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m2 m3 (dd_tick d) errv ab _ HP2 AEF2 ERR2 AUX2
                  MU3 WM3) as (AEF3 & ERR3 & AUX3 & HP3).
      { constructor; [|constructor; [|constructor]].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; exists b; cbn [fst snd]; split; [right; exact Hb| lia]| left; cbn [fst snd]; lia].
        - right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [left; reflexivity| lia]. }
      assert (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m3).
      { eapply rpres_trans; [exact RP2'|].
        eapply (ZdInitLibP.rpres_fresh st2 [(q0, A0, req_zc 1 5968)] (LB ++ LBL) m2 m3 (bv_unsigned sp) lo);
          [exact HP2| exact MU3| exact WM3| exact ATL| lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtPW.zdcXW, ZcHkStmtPW.gzdi_win, ZdStmtDP.ZSTRM_SIZE; left; lia|].
        constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                      split; [left; reflexivity| lia]| constructor]. }
      clear MU3 WM3 HP2 AEF2 ERR2 AUX2 RP2' FR2 ZS2.
      set (n := d_alloc_n d).
      set (BIT := aef_bit (d_sched32 d) (sched_ext (d_cfg d))).
      set (WS := Z.shiftl 1 (Deflate.di_wb9 wb)). set (HS := Z.shiftl 1 (ml + 7)). set (LBS := Z.shiftl 1 (ml + 6)).
      set (d1 := ZdInitHookZcP.d_grant d n q0 (req_zc 1 5968)).
      match goal with |- context [replayD raw_malloc raw_free (_ :: _ :: _ :: _ :: ?T) _] => set (TL := T) end.
      assert (WS0 : 0 < WS) by (unfold WS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (WS15 : WS <= 2^15) by (unfold WS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).
      assert (HS0 : 0 < HS) by (unfold HS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (HS16 : HS <= 2^16) by (unfold HS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).
      assert (LBS0 : 0 < LBS) by (unfold LBS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (LBS15 : LBS <= 2^15) by (unfold LBS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).

      assert (RQW : req_zc WS 2 = WS * 2) by (apply req_zc_small; lia).
      assert (RQH : req_zc HS 2 = HS * 2) by (apply req_zc_small; lia).
      assert (RQB : req_zc LBS 4 = LBS * 4) by (apply req_zc_small; lia).

      assert (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI ob (req_zc LBS 4) ++ ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2)
                    ++ ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 (zd_errc errv [ob; oh; op; ow])] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsS m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz HZ ow)
                                (ZdInitLibHzP.oval_hz HZ op) (ZdInitLibHzP.oval_hz HZ oh)) ->
         ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibHzP.obody_hz HZ m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzP.obody_hz HZ m5 ob (Z.to_nat (LBS * 4)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m5 ->
         implM psegsS (replayD raw_malloc raw_free TL
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))
                           (ZdInitModelP.tk4 n) ob (req_zc LBS 4))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz HZ ob))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegsS))).
      {

        exact (init2_zc_afterB d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB).
        }

      assert (AFTER_H : forall (ow op oh : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI oh (req_zc HS 2) ++ ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2)
                    ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick d)))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 (zd_errc errv [oh; op; ow])] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsS m5 S (ZdInitRawP.di_s3 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz HZ ow)
                                (ZdInitLibHzP.oval_hz HZ op)) ->
         ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibHzP.obody_hz HZ m5 oh (Z.to_nat (HS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m5 ->
         implM psegsS (replayD raw_malloc raw_free
                        (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelP.tk2 n) op (req_zc WS 2)) (ZdInitModelP.tk3 n) oh (req_zc HS 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz HZ oh))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) fc5 None m5 (seg_rom psegsS))).
      { intros ow op oh st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4 RP4.
        exact (init2_zc_afterH d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB AL AH LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB AFTER_B ow op oh st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c BW BP BH FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4 RP4).
      }

      assert (AFTER_P : forall (ow op : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI op (req_zc WS 2) ++ ZdInitLibP.oblkI ow (req_zc WS 2)
                    ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick d))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 (zd_errc errv [op; ow])] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsS m5 S (ZdInitRawP.di_s2 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzP.oval_hz HZ ow)) ->
         ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzP.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m5 ->
         implM psegsS (replayD raw_malloc raw_free
                        (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HS 2
                         :: ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelP.tk2 n) op (req_zc WS 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz HZ op))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) fc5 None m5 (seg_rom psegsS))).
      { intros ow op st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 RP4.
        exact (init2_zc_afterP d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0 errv junk0 junk1 HP LBL0 AEF ERR AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR PVB JL0 JL1 RQ1 DB AL AH LO0 NHX PVA PVI PVAB MLR STR DLR DWR W15 W8 WB9 m1 t1' a3' a7' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 b0 b1 b2 b3 b4 b5 b6 b7 bodyT FRM2 SO2 S ES MI2 ST2 RA1 RA2 RA3 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 AEF3 ERR3 AUX3 HP3 RP3 WS0 WS15 HS0 HS16 LBS0 LBS15 RQW RQH RQB AFTER_B AFTER_H ow op st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c BW BP FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 RP4).
      }

      assert (AFTER_W : forall (ow : option (bptr * Z * list byte)) (st4 : PState) (m4 : mem)
                 (FR4 : bvmap 5 word) (fc4 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow ->
         frm0 fc4 ->
         RHEAP st4 (ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st4)) <> Malloc.BrkUntried ->
         ps_so st4 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d)) ->
         mem_inv psegsS m4 -> stk psegsS m4 lo (bv_unsigned sp - 80) -> rw_cells psegsS m4 RERRNO [C4 (zd_errc errv [ow])] -> rauxv_ok m4 ab ->
         rw_cells psegsS m4 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m4 pv (ZdInitRawHzP.zs_st_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsS m4 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml) ->
         ZdInitLibHzP.obody_hz HZ m4 ow (Z.to_nat (WS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m4 ->
         implM psegsS (replayD raw_malloc raw_free
                        (ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) WS 2
                         :: ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HS 2
                         :: ZdInitModelHzP.zev_of_r req_zc (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))) st4 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzP.oval_hz HZ ow))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR4 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) fc4 None m4 (seg_rom psegsS))).
      { intros ow st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OB4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRaw2HzP.init2_seg2_hz AddrPS.f_zcalloc AddrPS.f_zcfree junk0 junk1 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibHzP.oval_hz HZ ow);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST4| clear - LOSP; lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | clear - MLR; lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 (dd_tick (dd_tick d)) (zd_errc errv [ow]) ab _ HP4 AEF4 ERR4 AUX4 MU5 WM5)
          as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtPW.zdcXW pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (ZdInitLibP.oblkI ow (req_zc WS 2) ++ [(q0, A0, req_zc 1 5968)]) (LB ++ LBL)
                    m4 m5 (bv_unsigned sp) lo); [rewrite <- app_assoc; exact HP4| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OB5 : ZdInitLibHzP.obody_hz HZ m5 ow (Z.to_nat (WS * 2))).
        { eapply ZdInitLibHzP.obody_tr_hz; [exact OB4| exact MU5| exact WM5|].
          intros q A b E. subst ow. cbn [ZdInitLibP.oblkI app] in HP4.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. cbn [map] in ND.
          apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
          assert (NE : blk_id (q, A, req_zc WS 2) <> blk_id (q0, A0, req_zc 1 5968))
            by (intros E; apply NI; cbn [blk_id fst] in E |- *; rewrite E; left; reflexivity).
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP4 (or_introl eq_refl) (or_intror (or_introl eq_refl)) NE)
            as [D|D].
          all: cbn [blk_addr blk_size fst snd] in D; rqa; unfold ZdInitHookZcP.ZC_HDR in *; cbn [disjoint_from].
          1: (rewrite Z2Nat.id by lia; lia).
          1: (rewrite Z2Nat.id by lia; lia). }
        clear MU5 WM5 HP4 AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OB4.

        eapply (ZdInitHookZcP.di_za ZAD ZAG) with (d := ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_zc WS 2))
          (dd := dd_tick (dd_tick d)) (LB := ZdInitLibP.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := zd_errc errv [ow]).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { exact BRK4. }
        { reflexivity. }
        { lia. }
        { lia. }
        { lia. }
        - intros BP t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))))
            with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_P ow None st4 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact FRM6.
          + exact HP6.
          + exact BRK4.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s2_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [apply in_or_app; right; left; reflexivity| lia].
            * rewrite di_s2_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OB5|].
            intros q A b E. subst ow. split; [left; reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; rewrite Z2Nat.id by lia; lia].
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BP q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            FRM6 HP6 BRK6 SO6 BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))))
            with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_P ow (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact FRM6.
          + exact HP6.
          + exact BRK6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s2_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [apply in_or_app; right; left; reflexivity| lia].
            * rewrite di_s2_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzP.obody_rp_hz HZ ZcHookZaP.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OB5|].
            intros q' A' b' E. subst ow. split; [left; reflexivity| rqg; unfold ZdInitHookZcP.ZC_HDR; rewrite Z2Nat.id by lia; lia].
          + cbn [ZdInitLibHzP.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }

      eapply (ZdInitHookZcP.di_za ZAD ZAG) with (d := d1) (dd := dd_tick d) (LB := (q0, A0, req_zc 1 5968) :: LB ++ LBL)
        (lo := lo) (ab := ab) (errv := errv).
      { unfold hook_preR. rewrite USP.
        split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
        split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST3|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
        split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
        split; [exact FRM2|].
        unfold dd_tick. rewrite d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
        split; [exact SCH|]. split; [rewrite m32_small by lia; lia|]. split; [rewrite m32_small by lia; lia|]. exact CFG. }
      { exact BRK2. }
      { reflexivity. }
      { unfold WS. pose proof (Z.shiftl_nonneg 1 (Deflate.di_wb9 wb)). rewrite Z.shiftl_1_l.
        split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]. }
      { lia. }
      { unfold WS. rewrite Z.shiftl_1_l. assert (2 ^ Deflate.di_wb9 wb <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). lia. }
      -- intros BW t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 FRM4 HP4 AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))))
          with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        eapply (AFTER_W None st2 m4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + exact BRK2.
        + exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + eapply rpres_rw_cells; [exact RP4| exact FR3| left; lia|].
          unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + eapply rpres_rw_cells; [exact RP4| exact ZS3| |].
          * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes; split; [right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
          * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
        + eapply rpres_rw_cells; [exact RP4| exact DS3| |].
          * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s1_size.
            cbn [blk_addr blk_size fst snd]. rqg. split; [left; reflexivity| lia].
          * rewrite di_s1_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + exact I.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
      -- intros BW q st4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 A body
           FRM4 HP4 BRK4 SO4 BODY AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))))
          with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        eapply (AFTER_W (Some (q, A, body)) st4 m4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + exact BRK4.
        + rewrite SO4. exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + eapply rpres_rw_cells; [exact RP4| exact FR3| left; lia|].
          unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + eapply rpres_rw_cells; [exact RP4| exact ZS3| |].
          * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; unfold ZdInitRawHzP.zs_st_hz; simpl_sizes; split; [right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
          * unfold ZdInitRawHzP.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
        + eapply rpres_rw_cells; [exact RP4| exact DS3| |].
          * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s1_size.
            cbn [blk_addr blk_size fst snd]. rqg. split; [left; reflexivity| lia].
          * rewrite di_s1_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + cbn [ZdInitLibHzP.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
  Qed.




  Section Chains.
    Hypothesis KM : forall n, BrkKeep.brk_keeps (raw_malloc n).
    Hypothesis KF : forall p, BrkKeep.brk_keeps (raw_free p).

    Theorem init2_zc_ok : ZcHkStmtPW.deflateInit2_zcPW.
    Proof using CK ZAD ZAG ZFR KM KF.
      unfold ZcHkStmtPW.deflateInit2_zcPW.
      intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0
        errv junk0 junk1 HP LBL0 AEF ERR ERRV BRK0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0
        PVR PVBC LR WR MR SR.
      apply ZHooksSFacts.zliftZC_implM_of.
      eapply implM_mono.
      { eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free KM KF).
        - eapply init2_zc_ok_nb; eassumption.
        - exact BRK0. }
      intros [[os zr] d1] st' ms' [HQ HB]. cbn [fst snd] in *. cbv beta iota in HQ |- *.
      set (L := ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) in *.
      destruct HQ as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL &
                      E & FRM' & DQ & AN & NBR & ND & LR' & HP' & SO & AEF' & MI' & ST' & ERR' & AUX' & RP & WR' & RC & OS).
      assert (D1 : exists n1, d1 = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n1) by (exists (d_alloc_n d1); exact DQ).
      destruct D1 as [n1 ->]. clear DQ.
      unfold BrkKeep.rtried in HB. unfold ZHooksSFacts.zc_errno_fix.
      exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL.
      destruct (ZHooksS.has_deny L) eqn:HD.
      -
        split; [exact E|]. split; [exact FRM'|].
        split; [exact (zcfix_shape_den d (nb ++ d_blocks d) n1)|].
        split; [right; exact (zcfix_errno_den (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n1))|].
        split; [exact AN|]. split; [exact NBR|]. split; [exact ND|]. split; [exact LR'|]. split; [exact HP'|].
        split; [exact HB|]. split; [exact SO|]. split; [exact AEF'|]. split; [exact MI'|]. split; [exact ST'|].
        split; [rewrite (zcfix_errno_den (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n1)); exact ERR'|].
        split; [exact AUX'|]. split; [exact RP|]. split; [exact WR'|]. split; [exact RC|]. exact OS.
      -
        split; [exact E|]. split; [exact FRM'|].
        split; [exact (zcfix_shape_ok d (nb ++ d_blocks d) n1)|].
        split; [left; reflexivity|].
        split; [exact AN|]. split; [exact NBR|]. split; [exact ND|]. split; [exact LR'|]. split; [exact HP'|].
        split; [exact HB|]. split; [exact SO|]. split; [exact AEF'|]. split; [exact MI'|]. split; [exact ST'|].
        split; [rewrite ERRV in ERR'; exact ERR'|].
        split; [exact AUX'|]. split; [exact RP|]. split; [exact WR'|]. split; [exact RC|]. exact OS.
    Qed.
  End Chains.
End Main.
