(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memset.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU ZcHkStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdInitModelU ZdInitRawU ZdInitLibU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndWalk1U ZdEndWalk1ZU ZdInitFailU ZdInitOkU ZdInitRstU ZdInitRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdReset2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdReset2RawU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeqInitU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitCellU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitRawHzU ZdInitLibHzU ZdInitRepHzU ZdInitRstHzU ZdInitRsHzU ZdInitModelHzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitRawZcU ZdInitBadZcU ZdInitHookZcU ZdInitEndZcU ZdInitFailZcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitEndZcSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitHookZcUE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookUE ZcHkStmtUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHkStmtSUW ZcHkStmtUEW.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitRsHzUW.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD.                                                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiPostU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.


Local Ltac in_widen Hb := apply in_app_or in Hb; destruct Hb as [Hb|Hb];
  repeat first [assumption | apply in_or_app; left; assumption | apply in_or_app; right].
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).


#[local] Abbreviation HZ := 0%Z.



Ltac rqg := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R end.
Ltac rqa := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R in * end.
Ltac rq_in H := repeat match goal with R : req_zc _ _ = _ |- _ => rewrite R in H end.

 
Ltac hl := rqa; unfold ZdInitHookZcUE.ZC_HDR in *; lia.

Lemma req_zc_small : forall i s, 0 <= i -> 0 <= s -> i * s < 2^32 -> req_zc i s = i * s.
Proof.
  intros i s I S L. unfold req_zc, ZIface.mul32, ZIface.wrap32.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. split; [nia| lia].
Qed.

Lemma zc_hdr0 : 0 <= HZ.
Proof. lia. Qed.

Lemma zc_X_img : forall a, ZcHookU.zc_X a -> AddrUS.img_lo <= a < AddrUS.img_hi.
Proof. intros a H. unfold ZcHookU.zc_X, PAEF_BLOCK in H. lia. Qed.

Lemma zcalloc_nz : bv_unsigned (Z_to_bv 64 AddrUS.f_zcalloc) <> 0.
Proof. rewrite unsigned_lit by lia. lia. Qed.

Lemma zcfree_nz : bv_unsigned (Z_to_bv 64 AddrUS.f_zcfree) <> 0.
Proof. rewrite unsigned_lit by lia. lia. Qed.

 
Lemma zs_zc_lens : forall (m : mem) pv j0 j1,
  rw_cells psegsUS m pv [CB 64 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j1] ->
  length j0 = 64%nat /\ length j1 = 24%nat.
Proof.
  intros m pv j0 j1 [[WF _] _]. cbn in WF. tauto.
Qed.

Lemma wr_at_join_zc : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at psegsUS m a n1 -> wr_at psegsUS m (a + n1) n2 -> wr_at psegsUS m a (n1 + n2).
Proof.
  intros m a n1 n2 N1 N2 (A0 & A1 & W1) (B0 & B1 & W2). split; [lia|]. split; [lia|]. intros i Hi.
  destruct (Z_lt_le_dec i n1) as [L|L]; [apply W1; lia|].
  replace (a + i) with (a + n1 + (i - n1)) by lia. apply W2. lia.
Qed.

Lemma wr_at_sub_zc : forall (m : mem) a n a' n', wr_at psegsUS m a n -> a <= a' -> a' + n' <= a + n -> wr_at psegsUS m a' n'.
Proof.
  intros m a n a' n' (A0 & A1 & W) L1 L2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W. lia.
Qed.

 
Lemma srep_at_HA_hz : forall za zf hdr m L HA HA' pv z ds S p, ds_gzhead ds = 0 ->
  ZdRepU.srep_at_hz za zf hdr m L HA pv z ds S p 0 -> ZdRepU.srep_at_hz za zf hdr m L HA' pv z ds S p 0.
Proof.
  intros za zf hdr m L HA HA' pv z ds S p G (ZS & PS & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj SH (conj _ R)))))). rewrite G. unfold ZRepU.gzh_addr. reflexivity.
Qed.

 
Lemma di_s1_size : forall b pv wr wb9 ml, Z.of_nat (cells_size (ZdInitRawU.di_s1 b pv wr wb9 ml)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s2_size : forall b pv wr wb9 ml W, Z.of_nat (cells_size (ZdInitRawU.di_s2 b pv wr wb9 ml W)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s3_size : forall b pv wr wb9 ml W P, Z.of_nat (cells_size (ZdInitRawU.di_s3 b pv wr wb9 ml W P)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s4_size : forall b pv wr wb9 ml W P H, Z.of_nat (cells_size (ZdInitRawU.di_s4 b pv wr wb9 ml W P H)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.

 


Definition zd_errc {A : Type} (errv : word) (l : list (option A)) : word :=
  if existsb ZdInitLibU.isnone l then Z_to_bv 64 12 else errv.

Lemma zd_errc_or : forall {A : Type} (errv : word) (ow op oh ob : option A),
  zd_errc errv [ob; oh; op; ow]
  = if (ZdInitLibU.isnone ow || ZdInitLibU.isnone op || ZdInitLibU.isnone oh || ZdInitLibU.isnone ob)%bool
    then Z_to_bv 64 12 else errv.
Proof.
  intros A errv ow op oh ob. unfold zd_errc. cbn [existsb].
  destruct (ZdInitLibU.isnone ow), (ZdInitLibU.isnone op), (ZdInitLibU.isnone oh), (ZdInitLibU.isnone ob); reflexivity.
Qed.



Lemma zlogD_den : forall (d : DS) (level wb ml st0 : Z), Deflate.di_bad level Z_DEFLATED wb ml st0 = false ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0
    (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d)
  = (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then true
     else ZdInitModelU.anyd (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (d_alloc_n d)).
Proof.
  intros d level wb ml st0 DB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. cbv beta.
  rewrite (ZdInitModelHzU.dinit_run_r req_zc G0 (mkZCall [] 0 zstrm0) level wb ml st0 (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
  cbn [zg_log]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.has_deny_rev.
  unfold ZdInitModelHzU.di_log_r, ZdInitModelU.anyd, ZdInitModelHzU.zev_of_r, ZdInitModelU.ob, ZdEndWalkU.oZF.
  set (bit := aef_bit (d_sched32 d) (sched_ext (d_cfg d))). set (n := d_alloc_n d).
  destruct (bit n); [reflexivity|].
  destruct (bit (ZdInitModelU.tk1 n)), (bit (ZdInitModelU.tk2 n)), (bit (ZdInitModelU.tk3 n)), (bit (ZdInitModelU.tk4 n));
    reflexivity.
Qed.

 
Lemma zlogD_bad : forall (d : DS) (level wb ml st0 : Z), Deflate.di_bad level Z_DEFLATED wb ml st0 = true ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0
    (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) = false.
Proof.
  intros d level wb ml st0 DB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. cbv beta. unfold Deflate.deflateInit2_m. rewrite DB. reflexivity.
Qed.



Section NbE.
  Context {rc : runConstT}.

  Definition deflateInit2_zcU_e_nb : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word) (junk0 junk1 : list byte),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsUS m -> ArmStmtSU.prelro_cells0 m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZdStmtDU.ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZdStmtDU.ZD_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsUS m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1] ->
      pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZdStmtDU.ZSTRM_SIZE ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZdStmtDU.ZSTRM_SIZE <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZdStmtDU.ZSTRM_SIZE <= ab)) ->
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      implM psegsUS (zliftD raw_malloc raw_free req_zc G0
                     (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZdStmtDU.ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO
               [C4 (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d)
                    then Z_to_bv 64 12 else errv)] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m'
             /\ wr_at psegsUS m' pv ZdStmtDU.ZSTRM_SIZE
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                             /\ (forall HA, ZdRepU.srep_def_h ZRepU.HK_ZC m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml)
                 (Z_to_bv 64 st0) (Z_to_bv 64 ZdStmtDU.U_ZLIB_VERSION_STR) (Z_to_bv 64 ZdStmtDU.ZSTRM_SIZE)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZdStmtDU.U_DEFLATEINIT2_) fc None m (seg_rom psegsUS)).
End NbE.

Local Strategy expand [dd_tick].
Section Main.
  Context {rc : runConstT}.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDU.ck_libDU (OP.mkFP F fc).
  Hypothesis ZAD : ZcHookUE.zc_zalloc_denied_e.
  Hypothesis ZAG : ZcHookUE.zc_zalloc_granted_e.
  Hypothesis ZFR : ZcHookU.zc_zfree_raw.

  Lemma init2_zc_after_b :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv level wb ml st0 : Z),
      forall (errv : word),
      forall (junk0 junk1 : list byte),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (URO : ArmStmtSU.prelro_cells0 m),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 5 < 2 ^ 31),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (PV8 : pv mod 8 = 0),
      forall (PV0 : 0 < pv),
      forall (PVBC : id ((exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)),
      forall (SR : - 2 ^ 31 <= st0 < 2 ^ 31),
      forall (JL0 : length junk0 = 64%nat),
      forall (JL1 : length junk1 = 24%nat),
      forall (RQ1 : req_zc 1 5968 = 1 * 5968),
      let Q : unit * DS -> PState -> machine_state -> Prop := fun (pr : unit * DS) (s' : PState) (ms' : machine_state) =>
        implM psegsUS ((modify (fun d0 : DS => sd_alloc_n d0 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)
                                                         then ZdInitModelU.tk1 (d_alloc_n d) else ZdInitModelU.tk5 (d_alloc_n d)));;;
                      ret (ZdInitModelU.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (Deflate.cs_init (mkZCall [] 0 zstrm0))
                             (d_alloc_n d) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0)) (snd pr)) s'
          (fun (r : option deflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) =>
             let '(os, zr, d') := r in
             exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                    (nb : list (N * (bptr * Z))) (NL : list block),
               ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
               /\ frm0 fc'
               /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
               /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 5
               /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
               /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
               /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
               /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp)
               /\ rw_cells psegsUS m' RERRNO [C4 (if (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then true
                                     else ZdInitModelU.anyd (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (d_alloc_n d))
                                 then Z_to_bv 64 12 else errv)]
               /\ rauxv_ok m' ab
               /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m'
               /\ wr_at psegsUS m' pv 112
               /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31
               /\ match os with
                  | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                               /\ (forall HA : Z -> option Z, ZdRepU.srep_def_h ZRepU.HK_ZC m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)
                               /\ ds_gzhead ds = 0
                  | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                  end) ms' in
      forall (PVA : id (pv + 112 <= ATOP \/ bv_unsigned sp <= pv)),
      forall (PVI : pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv),
      forall (PVAB : pv + 112 <= ab),
      forall (MLR : 1 <= ml <= 9),
      forall (STR : 0 <= st0 <= 4),
      forall (DLR : 0 <= Deflate.di_level level <= 9),
      forall (DWR : 8 <= Deflate.di_wb wb <= 15),
      forall (WB9 : 9 <= Deflate.di_wb9 wb <= 15),
      forall (m1 : mem),
      forall (jf : list byte),
      forall (t1' a3' a7' : word),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80),
      forall (B0 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (q0 : bptr),
      forall (st2 : PState),
      forall (t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a : word),
      forall (FRa : bvmap 5 word),
      forall (fca : bv 32),
      forall (m2 : mem),
      forall (A0 : Z),
      forall (bodyG : list byte),
      forall (S : Z),
      forall (ES : S = A0 + 0),
      forall (RA1 : 0 < A0),
      forall (RA2 : A0 mod 16 = 0),
      forall (RA4 : A0 + 1 * 5968 <= ATOP),
      forall (RA5 : id (A0 + 1 * 5968 <= AddrUS.img_lo \/ AddrUS.img_hi <= A0)),
      forall (PVS0 : id (pv + 112 <= S \/ S + 5968 <= pv)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (mz : mem),
      forall (body0 : list byte),
      forall (m3 : mem),
      forall (LEN0 : length body0 = 5968%nat),
      forall (HZ56 : init_u64 (ZdInitCellU.bor body0) 56 0 = 0),
      forall (SS0 : init_u32 (ZdInitCellU.bor body0) 172 0 = 0),
      let n : Z := d_alloc_n d in
      let BIT : Z -> bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
      let WS : Z := Z.shiftl 1 (Deflate.di_wb9 wb) in
      let HS : Z := Z.shiftl 1 (ml + 7) in
      let LBS : Z := Z.shiftl 1 (ml + 6) in
      let d1 : DS := ZdInitHookZcUE.d_grant d n q0 (req_zc 1 5968) in
      let TL : list zev := if ZdInitModelU.anyd BIT n then ZdEndWalkU.oZF (ZdInitModelU.ob (BIT (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n)) ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BIT (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n)) ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BIT (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n)) ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BIT (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)) ++ [ZF (Z.to_N n)] else [] in
      forall (WS0 : 0 < WS),
      forall (HS0 : 0 < HS),
      forall (LBS0 : 0 < LBS),
      forall (RQW : req_zc WS 2 = WS * 2),
      forall (RQH : req_zc HS 2 = HS * 2),
      forall (RQB : req_zc LBS 4 = LBS * 4),
      forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelU.tk1 n) = ZdInitLibU.isnone ow -> BIT (ZdInitModelU.tk2 n) = ZdInitLibU.isnone op ->
         BIT (ZdInitModelU.tk3 n) = ZdInitLibU.isnone oh -> BIT (ZdInitModelU.tk4 n) = ZdInitLibU.isnone ob ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibU.oblkI ob (req_zc LBS 4) ++ ZdInitLibU.oblkI oh (req_zc HS 2) ++ ZdInitLibU.oblkI op (req_zc WS 2)
                    ++ ZdInitLibU.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) ->
         mem_inv psegsUS m5 -> stk psegsUS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsUS m5 RERRNO [C4 (zd_errc errv [ob; oh; op; ow])] -> rauxv_ok m5 ab ->
         rw_cells psegsUS m5 (bv_unsigned sp + -80) (ZdInitRawU.di_frame jf ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsUS m5 pv (ZdInitRawHzU.zs_st_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsUS m5 S (ZdInitRawU.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzU.oval_hz HZ ow)
                                (ZdInitLibHzU.oval_hz HZ op) (ZdInitLibHzU.oval_hz HZ oh)) ->
         ZdInitLibHzU.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzU.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibHzU.obody_hz HZ m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzU.obody_hz HZ m5 ob (Z.to_nat (LBS * 4)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m5 ->
         implM psegsUS (replayD raw_malloc raw_free TL
                        (ZdInitLibU.dgo (ZdInitLibU.dgo (ZdInitLibU.dgo (ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelU.tk2 n) op (req_zc WS 2)) (ZdInitModelU.tk3 n) oh (req_zc HS 2))
                           (ZdInitModelU.tk4 n) ob (req_zc LBS 4))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x268))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzU.oval_hz HZ ob))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (Deflate.di_wrap wb))
                    (Z_to_bv 64 ml) (Z_to_bv 64 (Deflate.di_wb9 wb)) s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x268))) fc5 None m5 (seg_rom psegsUS)).
  Proof using CK ZAD ZAG ZFR.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab
      pv level wb ml st0 errv junk0 junk1 LBL0 URO ATL LOSP SPAB AB SP16 TP
      RAE SCH AN0 AN1 IDS PV8 PV0 PVBC SR JL0 JL1 RQ1 Q PVA
      PVI PVAB MLR STR DLR DWR WB9 m1 jf t1' a3' a7' USP B0 q0 st2
      t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca
      m2 A0 bodyG S ES RA1 RA2 RA4 RA5 PVS0 t0z t1z t2z a1z a2z
      a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 m3 LEN0 HZ56 SS0 n
      BIT WS HS LBS d1 TL WS0 HS0 LBS0 RQW RQH RQB.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.    
        intros ow op oh ob st5 m5 FR5 fc5 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH BB FRM5 HP5 SO5 AEF5 MI5 ST5 ERR5 AUX5 FRa5 ZS5 DS5 OBW5 OBP5 OBH5 OBB5 RP5.
         
        assert (B0n : BIT n = false) by exact B0.
        assert (TK1 : ZdInitModelU.tk1 n = n + 1) by (unfold ZdInitModelU.tk1; apply m32_small; lia).
        assert (TK2 : ZdInitModelU.tk2 n = n + 2) by (unfold ZdInitModelU.tk2; rewrite TK1, m32_small by lia; try lia).
        assert (TK3 : ZdInitModelU.tk3 n = n + 3) by (unfold ZdInitModelU.tk3; rewrite TK2, m32_small by lia; try lia).
        assert (TK4 : ZdInitModelU.tk4 n = n + 4) by (unfold ZdInitModelU.tk4; rewrite TK3, m32_small by lia; try lia).
        assert (TK5 : ZdInitModelU.tk5 n = n + 5) by (unfold ZdInitModelU.tk5; rewrite TK4, m32_small by lia; try lia).
        set (NB := ZdInitFailU.nb5 ow op oh ob n q0 (req_zc WS 2) (req_zc HS 2) (req_zc LBS 4) (req_zc 1 5968)).
        set (NL := ZdInitFailU.nl5 ow op oh ob q0 A0 (req_zc WS 2) (req_zc HS 2) (req_zc LBS 4) (req_zc 1 5968)).
        assert (ED5 : ZdInitLibU.dgo (ZdInitLibU.dgo (ZdInitLibU.dgo (ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2))
                        (ZdInitModelU.tk2 n) op (req_zc WS 2)) (ZdInitModelU.tk3 n) oh (req_zc HS 2))
                        (ZdInitModelU.tk4 n) ob (req_zc LBS 4) = sd_blocks d (NB ++ d_blocks d)).
        { unfold d1, ZdInitHookZcUE.d_grant. rewrite !ZdInitFailU.dgo_sd, TK1, TK2, TK3, TK4.
          unfold NB, ZdInitFailU.nb5. rewrite <- !app_assoc. reflexivity. }
        rewrite ED5.
        assert (HP5' : RHEAP st5 (NL ++ LB ++ LBL) m5) by (unfold NL, ZdInitFailU.nl5; rewrite <- !app_assoc; exact HP5).
        assert (INS : In (q0, A0, req_zc 1 5968) (NL ++ LB ++ LBL))
          by (apply in_or_app; left; unfold NL; apply ZdInitFailU.nl5_in_s).
         
        assert (COW : (ZdInitLibU.isnone ow = true /\ ZdInitLibHzU.oval_hz HZ ow = 0)
                     \/ (ZdInitLibU.isnone ow = false /\ ZdInitHookZcUE.ZC_HDR < ZdInitLibHzU.oval_hz HZ ow
                         /\ ZdInitLibHzU.oval_hz HZ ow - ZdInitHookZcUE.ZC_HDR + req_zc WS 2 <= ATOP)).
        { eapply (ZdInitLibHzU.oval_cases_hz HZ); [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailU.nl5_in_w; exact E. }
        assert (COP : (ZdInitLibU.isnone op = true /\ ZdInitLibHzU.oval_hz HZ op = 0)
                     \/ (ZdInitLibU.isnone op = false /\ ZdInitHookZcUE.ZC_HDR < ZdInitLibHzU.oval_hz HZ op
                         /\ ZdInitLibHzU.oval_hz HZ op - ZdInitHookZcUE.ZC_HDR + req_zc WS 2 <= ATOP)).
        { eapply (ZdInitLibHzU.oval_cases_hz HZ); [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailU.nl5_in_p; exact E. }
        assert (COH : (ZdInitLibU.isnone oh = true /\ ZdInitLibHzU.oval_hz HZ oh = 0)
                     \/ (ZdInitLibU.isnone oh = false /\ ZdInitHookZcUE.ZC_HDR < ZdInitLibHzU.oval_hz HZ oh
                         /\ ZdInitLibHzU.oval_hz HZ oh - ZdInitHookZcUE.ZC_HDR + req_zc HS 2 <= ATOP)).
        { eapply (ZdInitLibHzU.oval_cases_hz HZ); [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailU.nl5_in_h; exact E. }
        assert (COB : (ZdInitLibU.isnone ob = true /\ ZdInitLibHzU.oval_hz HZ ob = 0)
                     \/ (ZdInitLibU.isnone ob = false /\ ZdInitHookZcUE.ZC_HDR < ZdInitLibHzU.oval_hz HZ ob
                         /\ ZdInitLibHzU.oval_hz HZ ob - ZdInitHookZcUE.ZC_HDR + req_zc LBS 4 <= ATOP)).
        { eapply (ZdInitLibHzU.oval_cases_hz HZ); [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailU.nl5_in_b; exact E. }
        assert (OVB : 0 <= ZdInitLibHzU.oval_hz HZ ow < 2^47 /\ 0 <= ZdInitLibHzU.oval_hz HZ op < 2^47 /\ 0 <= ZdInitLibHzU.oval_hz HZ oh < 2^47
                      /\ 0 <= ZdInitLibHzU.oval_hz HZ ob < 2^47).
        {  
          clear - COW COP COH COB AH RQW RQH RQB WS0 HS0 LBS0. rqa; unfold ZdInitHookZcUE.ZC_HDR in *.
          refine (conj _ (conj _ (conj _ _)));
            [destruct COW as [(_ & W0)|(_ & W1 & W2)]| destruct COP as [(_ & P0)|(_ & P1 & P2)]
            | destruct COH as [(_ & H0)|(_ & H1 & H2)]| destruct COB as [(_ & B0')|(_ & B1 & B2)]]; lia. }
         
        assert (ZNW : ZdInitLibHzU.oval_hz HZ ow = 0 -> ZdInitLibU.isnone ow = true)
          by (destruct COW as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold ZdInitHookZcUE.ZC_HDR in X; lia]).
        assert (ZNP : ZdInitLibHzU.oval_hz HZ op = 0 -> ZdInitLibU.isnone op = true)
          by (destruct COP as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold ZdInitHookZcUE.ZC_HDR in X; lia]).
        assert (ZNH : ZdInitLibHzU.oval_hz HZ oh = 0 -> ZdInitLibU.isnone oh = true)
          by (destruct COH as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold ZdInitHookZcUE.ZC_HDR in X; lia]).
        assert (ZNB : ZdInitLibHzU.oval_hz HZ ob = 0 -> ZdInitLibU.isnone ob = true)
          by (destruct COB as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold ZdInitHookZcUE.ZC_HDR in X; lia]).
        assert (NZW : ZdInitLibHzU.oval_hz HZ ow <> 0 -> ZdInitLibU.isnone ow = false)
          by (destruct COW as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZP : ZdInitLibHzU.oval_hz HZ op <> 0 -> ZdInitLibU.isnone op = false)
          by (destruct COP as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZH : ZdInitLibHzU.oval_hz HZ oh <> 0 -> ZdInitLibU.isnone oh = false)
          by (destruct COH as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZB : ZdInitLibHzU.oval_hz HZ ob <> 0 -> ZdInitLibU.isnone ob = false)
          by (destruct COB as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        clear COW COP COH COB.
         
        assert (ZE5 : ro_cells psegsUS m5 AddrUS.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrUS.d_z_errmsg)]).
        { eapply ZdInitLibU.rpres_ro_cells; [exact RP5| | |].
          - apply ZdInitLibU.ro_C8_pristine'; [exact URO| vm_compute; reflexivity| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO; lia
                                             | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI; lia].
          - right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. cbn. lia.
          - cbn. unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE. intros a Ha [X|X]; [try unfold id in PVI; lia| unfold PAEF_BLOCK in X; lia]. }
        assert (ZM5 : ro_cells psegsUS m5 (addr! (AddrUS.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrUS.d_lit_zerr_insufficient_memory)]).
        { eapply ZdInitLibU.rpres_ro_cells; [exact RP5| | |].
          - apply ZdInitLibU.ro_C8_pristine'; [exact URO| vm_compute; reflexivity| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO; lia
                                             | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI; lia].
          - right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. cbn. lia.
          - cbn. unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE. intros a Ha [X|X]; [try unfold id in PVI; lia| unfold PAEF_BLOCK in X; lia]. }
         
        apply implM_prefix'.
        eapply (ZdInitRawHzU.init2_seg5_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 _ m5 FR5 fc5) with (sp := sp) (lo := lo) (pv := pv) (S := S)
          (W := ZdInitLibHzU.oval_hz HZ ow) (P := ZdInitLibHzU.oval_hz HZ op) (H := ZdInitLibHzU.oval_hz HZ oh) (B := ZdInitLibHzU.oval_hz HZ ob);
          [exact MI5| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST5| clear - LOSP; lia| exact FRa5
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS5| exact DS5
          | exact MLR| exact WB9| clear - OVB; lia| clear - OVB; lia| clear - OVB; lia| clear - OVB; lia| clear - OVB; lia| exact PVI| clear - ES RA5; unfold id in RA5; lia| exact ZE5| exact ZM5| | ].
        -  
          intros mF MIF STF FRF ZSF DSF MUF WMF NUL a3x.
          apply evt_done.
          assert (ANY : (ZdInitLibU.isnone ow || ZdInitLibU.isnone op || ZdInitLibU.isnone oh || ZdInitLibU.isnone ob)%bool = true).
          { destruct NUL as [E|[E|[E|E]]]; [rewrite (ZNW E)| rewrite (ZNP E)| rewrite (ZNH E)| rewrite (ZNB E)];
              rewrite ?orb_true_r; reflexivity. }
          clear NUL.
           
          destruct (ZdInitFailU.dsF_fields G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as (DSTAT & DSELF & DWIN & DPRV & DHD & DPB).
          rewrite BW, TK1 in DWIN. rewrite BP, TK2 in DPRV. rewrite BH, TK3 in DHD. rewrite BB, TK4 in DPB.
          pose proof (ZdInitFailU.dsF_check G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as DCHK.
          pose proof (ZdInitFailU.de_frees_dsF G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as EF.
          rewrite BW, BP, BH, BB, TK1, TK2, TK3, TK4 in EF.
          set (DF := ZdInitFailU.dsF G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml) in *.
          assert (EF' : ZdEndWalk1ZU.de_frees DF = map fst NB)
            by (change (ZdEndWalk1ZU.de_frees DF) with (ZdEndWalk1U.de_frees DF); rewrite EF; unfold NB; rewrite ZdInitFailU.nb5_keys; reflexivity).
          unfold TL, ZdInitModelU.anyd. rewrite BW, BP, BH, BB, ANY.
          match goal with |- implM _ (replayD _ _ ?LOG _) _ _ _ => replace LOG with (map ZF (ZdEndWalk1ZU.de_frees DF)) end.
          2: { rewrite EF'. unfold NB. rewrite ZdInitFailU.nb5_keys, !map_app, !ZdEndWalk1ZU.map_ZF_oblk, TK1, TK2, TK3, TK4.
               reflexivity. }
           
          destruct (ZdInitLibU.keep_lib st5 (NL ++ LB ++ LBL) m5 mF _ (zd_errc errv [ob; oh; op; ow]) ab _ HP5' AEF5 ERR5 AUX5 MUF WMF)
            as (AEFF & ERRF & AUXF & HPF).
          { constructor; [|constructor; [|constructor]].
            - right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg. split; [exact INS| lia].
            - destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
                split; [in_widen Hb| clear - B1 B2; lia]| left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia]. }
          assert (RPF : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m5 mF).
          { eapply (ZdInitLibU.rpres_fresh st5 NL (LB ++ LBL) m5 mF (bv_unsigned sp) lo);
              [exact HP5'| exact MUF| exact WMF| exact ATL| lia|].
            constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                          split; [unfold NL; apply ZdInitFailU.nl5_in_s| lia]|].
            constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; left; lia| constructor]. }
          destruct (ZdInitLibHzU.zs_fail_parts_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 mF pv S ZSF) as (MSGF & ZS4F).
          pose proof (ZdInitLibU.di_s5_size body0 pv 666 (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzU.oval_hz HZ ow)
                        (ZdInitLibHzU.oval_hz HZ op) (ZdInitLibHzU.oval_hz HZ oh) (ZdInitLibHzU.oval_hz HZ ob)) as SZ5.
          assert (SN : 0 <= S) by lia.
          pose proof (ZdInitLibU.sub_C8 mF S 5968 _ 0 pv DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C00.
          rewrite Z.add_0_r in C00.
          pose proof (ZdInitLibU.sub_C4 mF S 5968 _ 8 666 DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C08.
          pose proof (ZdInitLibU.sub_C8 mF S 5968 _ 16 (ZdInitLibHzU.oval_hz HZ ob) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C16.
          pose proof (ZdInitLibU.sub_C8 mF S 5968 _ 96 (ZdInitLibHzU.oval_hz HZ ow) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C96.
          pose proof (ZdInitLibU.sub_C8 mF S 5968 _ 112 (ZdInitLibHzU.oval_hz HZ op) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C112.
          pose proof (ZdInitLibU.sub_C8 mF S 5968 _ 120 (ZdInitLibHzU.oval_hz HZ oh) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C120.
           
          eapply (ZdInitEndZcSU.dend_replay_zcL ZFR) with (LB := LB) (LBL := NL ++ LBL) (lo := lo) (ab := ab) (errv := zd_errc errv [ob; oh; op; ow])
            (ds := DF) (pv := pv) (S := S) (opq := 0) (PB := ZdInitLibHzU.oval_hz HZ ob) (HD := ZdInitLibHzU.oval_hz HZ oh)
            (PR := ZdInitLibHzU.oval_hz HZ op) (WN := ZdInitLibHzU.oval_hz HZ ow).
          + eapply RHEAP_perm; [exact HPF| apply Permutation_app_swap_app].
          + rewrite d_blocks_sd. apply lbl_rel_app; [unfold NB, NL; apply ZdInitFailU.nb5_rel| exact LBL0].
          + rewrite d_blocks_sd. unfold NB. apply ZdInitFailU.nb5_nodup_app; [exact AN0| exact IDS].
          + exact ERRF.
          + exact AUXF.
          + exact MIF.
          + rewrite USP. replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia. exact STF.
          + exact ATL.
          + rewrite USP. unfold ZdEndWalk1ZU.DE_STACK_U. lia.
          + rewrite USP. lia.
          + exact AB.
          + exact TP.
          + exact ZS4F.
          + exact PV0.
          + lia.
          + exact PV8.
          +  
            rewrite d_blocks_sd, EF'.
            destruct (ZdInitFailU.front_rems NB NL (d_blocks d) LBL ltac:(unfold NB, NL; apply ZdInitFailU.nb5_rel)) as (_ & ELRw).
            rewrite ELRw.
            rewrite USP. destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; split; [exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
          + exact PVAB.
          + clear - PVA ATL LOSP USP. unfold id in PVA. try rewrite USP. lia.
          + exact C00.
          + rewrite DSTAT. exact C08.
          + exact C16.
          + exact C96.
          + exact C112.
          + exact C120.
          + lia.
          + lia.
          + rewrite ES. Z.div_mod_to_equations. lia.
          + exact DCHK.
          + rewrite DSTAT. unfold FINISH_STATE. lia.
          + exists (q0, A0, req_zc 1 5968). rewrite d_blocks_sd, DSELF.
            split; [unfold NB, NL; apply ZdInitFailU.nb5_self; exact AN0|].
            cbn [blk_addr blk_size fst snd]. rqg; unfold ZdInitHookZcUE.ZC_HDR. split; lia.
          + rewrite d_blocks_sd, DPB. unfold NB, NL. apply ZdInitFailZcU.nb5_dptr_b_zc; try exact AN0.
          + rewrite d_blocks_sd, DHD. unfold NB, NL. apply ZdInitFailZcU.nb5_dptr_h_zc; try exact AN0.
          + rewrite d_blocks_sd, DPRV. unfold NB, NL. apply ZdInitFailZcU.nb5_dptr_p_zc; try exact AN0.
          + rewrite d_blocks_sd, DWIN. unfold NB, NL. apply ZdInitFailZcU.nb5_dptr_w_zc; try exact AN0.
          + rewrite EF'. unfold NB. apply ZdInitFailU.nb5_nodup; try exact AN0.
          +  
            intros stk mk t0k t1k t2k a1k a2k a3k a4k a5k a6k a7k t3k t4k t5k t6k HPk SOk MIk STk ERRk AUXk ZSk RPk.
            rewrite d_blocks_sd, EF' in HPk, RPk |- *.
            destruct (ZdInitFailU.front_rems NB NL (d_blocks d) LBL ltac:(unfold NB, NL; apply ZdInitFailU.nb5_rel))
              as (EBR & ELR).
            rewrite ELR in HPk, RPk. rewrite EBR. rewrite USP in STk, RPk.
            replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x31c))))
              with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x31c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
            assert (FRk : rw_cells psegsUS mk (bv_unsigned sp + -80) (ZdInitRawU.di_frame jf ra s0 s1 s2 s3 s4 s5 s6 s7)).
            { eapply rpres_rw_cells; [exact RPk| exact FRF| left; lia|].
              unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. unfold id in PVA. lia. }
            eapply evt_cut.
            { eapply (ZdInitRawU.init2_seg6 mk FR5 fc5) with (sp := sp) (lo := lo);
                [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact STk| lia| exact FRk]. }
            intros ms6 (E6 & ST6). subst ms6. apply evt_done.
            unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
            apply implM_modify_ret'. apply evt_done.
            unfold ZdInitModelU.di_res. rewrite B0n. cbv beta iota zeta.
            unfold ZdInitModelU.anyd. rewrite BW, BP, BH, BB, ANY. cbv beta iota zeta.
             
            destruct AEFF as (ARF & NCF & ELF & (restF & RL1 & EXTF)). unfold dd_tick in *.
            unfold PAEF_BLOCK, PAEF_EXT in ARF, NCF, ELF, EXTF.
            assert (AR6 : rw_cells psegsUS mk (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
              by (eapply rpres_rw_cells; [exact RPk| exact ARF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; clear - Ha HX PVI; lia]).
            match type of NCF with rw_cells _ _ ?X ?cs => assert (NC6 : rw_cells psegsUS mk X cs)
              by (eapply rpres_rw_cells; [exact RPk| exact NCF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; clear - Ha HX PVI; lia]) end.
            match type of ELF with rw_cells _ _ ?X ?cs => assert (EL6 : rw_cells psegsUS mk X cs)
              by (eapply rpres_rw_cells; [exact RPk| exact ELF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; clear - Ha HX PVI; lia]) end.
            match type of EXTF with rw_cells _ _ ?X ?cs => assert (EXT6 : rw_cells psegsUS mk X cs)
              by (eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096); [reflexivity| exact RPk| exact EXTF
                  | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| intros a Ha HX; cbv beta in HX; clear - Ha HX PVI; lia]) end.
            clear ARF NCF ELF EXTF.
            do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
            split; [reflexivity|]. split; [exact FRM5|].
            split; [rewrite ?sd_blocks_sd_blocks, ?d_alloc_n_sd; cbn [app]; reflexivity|].
            split; [rewrite d_alloc_n_sd, TK5; lia|].
            split; [intros b []|]. split; [constructor|].
            split; [exact I|].
            split; [cbn [app]; exact HPk|].
            split; [rewrite SOk; exact SO5|].
            split.
            { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
              split; [exact AR6|]. split; [exact NC6|]. split; [exact EL6|]. exists restF. split; [exact RL1| exact EXT6]. }
            split; [exact MIk|]. split; [exact ST6|]. split; [rewrite zd_errc_or, ANY in ERRk; exact ERRk|]. split; [exact AUXk|].
            split.
            { eapply rpres_trans; [exact RP5|]. eapply rpres_trans; [exact RPF|].
              eapply rpres_weaken; [exact RPk| clear - LOSP; lia| intros b Hb; exact Hb
                                   | intros a Xa; cbv beta in Xa; unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; left; clear - Xa; lia]. }
             
            split.
            { assert (WF : wr_at psegsUS mF pv 112)
                by (eapply rw_cells_wr_at; [exact ZSF| unfold ZdInitRawHzU.zs_fail_hz; simpl_sizes; lia]).
              assert (RZ : forall A k, pv <= A -> A + k <= pv + 112 -> rclient_range (LB ++ LBL) (bv_unsigned sp - 80) A k).
              { intros A k HA1 HA2. destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                  [right; right; exists b; split; [in_widen Hb| clear - B1 B2 HA1 HA2; lia]
                  | left; clear - PF1 PF2 HA1 HA2; lia]. }
               
              change 112 with (56 + 8 + 48). apply wr_at_join_zc; [lia| lia| |].
              - apply wr_at_join_zc; [lia| lia| |].
                + eapply rpres_wr_at; [exact RPk| eapply (wr_at_sub_zc mF pv 112); [exact WF| clear - WF; lia| clear - WF; lia]
                                      | apply RZ; clear - WF; lia| intros a Ha HX; cbv beta in HX; clear - Ha HX; lia].
                + eapply rw_cells_wr_at; [exact ZSk| unfold ZiEndWalkU.zs4_cells; simpl_sizes; lia].
              - eapply rpres_wr_at; [exact RPk| eapply (wr_at_sub_zc mF pv 112); [exact WF| clear - WF; lia| clear - WF; lia]
                                    | apply RZ; clear - WF; lia| intros a Ha HX; cbv beta in HX; clear - Ha HX; lia]. }
            split; [cbn [zr_rc zret_of_cs]; unfold Z_MEM_ERROR; lia|].
            split; [cbn [zr_rc zret_of_cs]; unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity| reflexivity].
        -  
          intros mO a1o a2o a3o MIO STO ZSO DSO MUO WMO NW NP NH NBz.
          pose proof (NZW NW) as IW. pose proof (NZP NP) as IP. pose proof (NZH NH) as IH. pose proof (NZB NBz) as IB.
          clear ZNW ZNP ZNH ZNB NZW NZP NZH NZB.
          destruct ow as [[[qW Aw] bW]|]; [|discriminate IW].
          destruct op as [[[qP Ap] bP]|]; [|discriminate IP].
          destruct oh as [[[qH Ah] bH]|]; [|discriminate IH].
          destruct ob as [[[qB Ab] bB]|]; [|discriminate IB].
          clear IW IP IH IB NW NP NH NBz.
          cbn [ZdInitLibU.isnone ZdInitLibHzU.oval_hz ZdInitLibHzU.obody_hz ZdInitLibU.oblkI] in BW, BP, BH, BB, OBW5, OBP5, OBH5, OBB5,
            OVB, HP5 |- *.
          assert (NLE : NL = [(qB, Ab, req_zc LBS 4); (qH, Ah, req_zc HS 2); (qP, Ap, req_zc WS 2); (qW, Aw, req_zc WS 2);
                              (q0, A0, req_zc 1 5968)]) by (unfold NL; apply ZdInitFailU.nl5_all).
          pose proof (ZdInitFailU.nb5_all qW Aw bW qP Ap bP qH Ah bH qB Ab bB n q0 A0 (req_zc WS 2) (req_zc HS 2)
                        (req_zc LBS 4) (req_zc 1 5968) (d_blocks d) LBL AN0) as LK.
          cbv zeta in LK. fold NB NL in LK. destruct LK as (LKS & LKW & LKP & LKH & LKB).
          assert (WRR : 0 <= Deflate.di_wrap wb <= 2)
            by (unfold Deflate.di_wrap; destruct (wb <? 0); [|destruct (15 <? wb)]; lia).
           
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qW, Aw, req_zc WS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; right; left; reflexivity)) as (RW1 & RW2 & RW3 & RW4 & RW5).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qP, Ap, req_zc WS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; left; reflexivity)) as (RP1' & RP2'' & RP3' & RP4' & RP5').
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qH, Ah, req_zc HS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; left; reflexivity)) as (RH1 & RH2 & RH3 & RH4 & RH5).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qB, Ab, req_zc LBS 4) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; left; reflexivity)) as (RB1 & RB2 & RB3 & RB4 & RB5).
          cbn [blk_addr blk_size fst snd] in RW1, RW2, RW3, RW4, RW5, RP1', RP2'', RP3', RP4', RP5', RH1, RH2, RH3, RH4, RH5,
            RB1, RB2, RB3, RB4, RB5.
          rq_in RW3; rq_in RW4; rq_in RW5; rq_in RP3'; rq_in RP4'; rq_in RP5'; rq_in RH3; rq_in RH4; rq_in RH5;
            rq_in RB3; rq_in RB4; rq_in RB5.
           
          assert (IMG : id (((0 < S /\ S + 5968 <= AddrUS.img_lo) \/ AddrUS.img_hi <= S)
                        /\ ((0 < Aw + ZdInitHookZcUE.ZC_HDR /\ Aw + ZdInitHookZcUE.ZC_HDR + 2 * Z.shiftl 1 (Deflate.di_wb9 wb) <= AddrUS.img_lo)
                            \/ AddrUS.img_hi <= Aw + ZdInitHookZcUE.ZC_HDR)
                        /\ ((0 < Ap + ZdInitHookZcUE.ZC_HDR /\ Ap + ZdInitHookZcUE.ZC_HDR + 2 * Z.shiftl 1 (Deflate.di_wb9 wb) <= AddrUS.img_lo)
                            \/ AddrUS.img_hi <= Ap + ZdInitHookZcUE.ZC_HDR)
                        /\ ((0 < Ah + ZdInitHookZcUE.ZC_HDR /\ Ah + ZdInitHookZcUE.ZC_HDR + 2 * Z.shiftl 1 (ml + 7) <= AddrUS.img_lo)
                            \/ AddrUS.img_hi <= Ah + ZdInitHookZcUE.ZC_HDR)
                        /\ ((0 < Ab + ZdInitHookZcUE.ZC_HDR /\ Ab + ZdInitHookZcUE.ZC_HDR + Z.shiftl 1 (ml + 6) * 4 <= AddrUS.img_lo)
                            \/ AddrUS.img_hi <= Ab + ZdInitHookZcUE.ZC_HDR))).
          { unfold id, ZdInitHookZcUE.ZC_HDR, WS, HS, LBS in *.
            refine (conj _ (conj _ (conj _ (conj _ _))));
              [clear - ES RA1 RA5; lia| clear - RW1 RW5; lia| clear - RP1' RP5'; lia| clear - RH1 RH5; lia
              | clear - RB1 RB5; lia]. }
           
          assert (BO5 : id (ZdRepU.blk_out (q0, A0, req_zc 1 5968) /\ ZdRepU.blk_out (qW, Aw, req_zc WS 2)
                            /\ ZdRepU.blk_out (qP, Ap, req_zc WS 2) /\ ZdRepU.blk_out (qH, Ah, req_zc HS 2)
                            /\ ZdRepU.blk_out (qB, Ab, req_zc LBS 4))).
          { unfold id, ZdRepU.blk_out. cbn [blk_addr blk_size fst snd]. rqg.
            refine (conj _ (conj _ (conj _ (conj _ _))));
              [clear - RA1 RA5; unfold id in RA5; lia| clear - RW1 RW5; lia| clear - RP1' RP5'; lia| clear - RH1 RH5; lia
              | clear - RB1 RB5; lia]. }
          clear RW5 RP5' RH5 RB5.
           
          assert (FWO : Forall (fun iv : Z * Z => (exists b, In b ((q0, A0, req_zc 1 5968) :: LB ++ LBL) /\ blk_addr b <= fst iv
                                                   /\ snd iv <= blk_addr b + blk_size b) \/ ATOP <= fst iv)
                          [(S, S + 5968); (pv + 48, pv + 56)]).
          { constructor; [left; exists (q0, A0, req_zc 1 5968); cbn [blk_addr blk_size fst snd]; rqg;
                          split; [left; reflexivity| clear - ES; lia]|].
            constructor; [destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                          [left; exists b; cbn [fst snd]; split; [right; in_widen Hb| clear - B1 B2; lia]
                          | right; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia]| constructor]. }
          assert (HP5s : RHEAP st5 ([(qB, Ab, req_zc LBS 4); (qH, Ah, req_zc HS 2); (qP, Ap, req_zc WS 2); (qW, Aw, req_zc WS 2)]
                                   ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5) by exact HP5.
          assert (OBWO : ZdInitLibHzU.obody_hz HZ mO (Some (qW, Aw, bW)) (Z.to_nat (WS * 2))).
          { eapply (ZdInitLibHzU.obody_tr_split'_hz HZ zc_hdr0 st5); [exact HP5s| exact OBW5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; right; right; left; reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; rewrite Z2Nat.id by lia; lia]. }
          assert (OBPO : ZdInitLibHzU.obody_hz HZ mO (Some (qP, Ap, bP)) (Z.to_nat (WS * 2))).
          { eapply (ZdInitLibHzU.obody_tr_split'_hz HZ zc_hdr0 st5); [exact HP5s| exact OBP5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; right; left; reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; rewrite Z2Nat.id by lia; lia]. }
          assert (OBHO : ZdInitLibHzU.obody_hz HZ mO (Some (qH, Ah, bH)) (Z.to_nat (HS * 2))).
          { eapply (ZdInitLibHzU.obody_tr_split'_hz HZ zc_hdr0 st5); [exact HP5s| exact OBH5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; left; reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; rewrite Z2Nat.id by lia; lia]. }
          assert (OBBO : ZdInitLibHzU.obody_hz HZ mO (Some (qB, Ab, bB)) (Z.to_nat (LBS * 4))).
          { eapply (ZdInitLibHzU.obody_tr_split'_hz HZ zc_hdr0 st5); [exact HP5s| exact OBB5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [left; reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; rewrite Z2Nat.id by lia; lia]. }
          cbn [ZdInitLibHzU.obody_hz] in OBWO, OBPO, OBHO, OBBO.
          destruct OBWO as (CWO & LWO), OBPO as (CPO & LPO), OBHO as (CHO & LHO), OBBO as (CBO & LBO).
          clear OBW5 OBP5 OBH5 OBB5 FWO HP5s.
           
          destruct (ZdInitLibU.keep_lib st5 (NL ++ LB ++ LBL) m5 mO _ errv ab _ HP5' AEF5 ERR5 AUX5 MUO WMO)
            as (AEFO & ERRO & AUXO & HPO).
          { constructor; [|constructor; [|constructor]].
            - right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
              split; [exact INS| clear - ES; lia].
            - destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
                split; [in_widen Hb| clear - B1 B2; lia]| left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia]. }
          assert (RPO : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m5 mO).
          { eapply (ZdInitLibU.rpres_fresh st5 NL (LB ++ LBL) m5 mO (bv_unsigned sp) lo);
              [exact HP5'| exact MUO| exact WMO| exact ATL| lia|].
            constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                          split; [exact (ZdInitFailU.nl5_in_s _ _ _ _ _ _ _ _ _ _)| clear - ES; lia]|].
            constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; left;
                          clear - Ha; lia| constructor]. }
          assert (CTO : ro_cells psegsUS mO AddrUS.d_configuration_table [CB 160 ZdReset2RawU.cfg_tab_bytes]).
          { assert (RCT : rclient_range (LB ++ LBL) (bv_unsigned sp) AddrUS.d_configuration_table 160)
              by (right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia).
            assert (XCT : forall a, AddrUS.d_configuration_table <= a < AddrUS.d_configuration_table + 160 -> ~ ZcHkStmtSUW.zdcXW pv a)
              by (unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; intros a Ha [X|X]; [try unfold id in PVI; clear - Ha X PVI; lia| unfold PAEF_BLOCK in X; clear - Ha X; lia]).
            eapply ZdInitLibU.rpres_ro_cells; [exact RPO| | exact RCT| exact XCT].
            eapply ZdInitLibU.rpres_ro_cells; [exact RP5| exact (ZdReset2U.cfg_tab_cells m URO)| exact RCT| exact XCT]. }
           
          set (L5 := bmap (NB ++ d_blocks d) (NL ++ LBL)).
          set (TW := ZdInitRepU.twinI body0 bW bP bH bB (Z.to_N n) (Z.to_N (ZdInitModelU.tk1 n)) (Z.to_N (ZdInitModelU.tk2 n))
                       (Z.to_N (ZdInitModelU.tk3 n)) (Z.to_N (ZdInitModelU.tk4 n)) (Deflate.cs_init ZdInitOkU.zc0)
                       (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0 (Ab + ZdInitHookZcUE.ZC_HDR)).
          assert (SR0 : ZdInitRstHzU.srep_atI0_hz AddrUS.f_zcalloc AddrUS.f_zcfree HZ mO L5 (fun _ => None) pv zstrm0 TW S (DSLayout.DSP pv (Aw + ZdInitHookZcUE.ZC_HDR) (Ap + ZdInitHookZcUE.ZC_HDR)
                                                                      (Ah + ZdInitHookZcUE.ZC_HDR) (Ab + ZdInitHookZcUE.ZC_HDR)) 0).
          { unfold WS, HS, LBS in *.
            eapply (ZdInitRepHzU.init_srepI0_hz AddrUS.f_zcalloc AddrUS.f_zcfree HZ junk0 junk1 JL0 JL1 mO L5 (fun _ => None) S body0 bW bP bH bB);
              [exact ZSO| exact DSO| exact LEN0| exact HZ56| exact CWO| exact LWO| clear - WS0; rewrite Z2Nat.id by lia; lia
              | exact CPO| exact LPO| clear - WS0; rewrite Z2Nat.id by lia; lia
              | exact CHO| exact LHO| clear - HS0; rewrite Z2Nat.id by lia; lia
              | exact CBO| exact LBO| clear - LBS0; rewrite Z2Nat.id by lia; lia
              | exact WRR| exact WB9| exact MLR| exact DLR| exact PV0| exact PV8| clear - PVAB AB; lia| clear - ES RA1; lia
              | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia
              

              | exact (proj1 IMG)| clear - ES RA4 AH; lia
              | exact (proj1 (proj2 IMG))| clear - RW4 AH; unfold ZdInitHookZcUE.ZC_HDR; lia
              | exact (proj1 (proj2 (proj2 IMG)))| clear - RP4' AH; unfold ZdInitHookZcUE.ZC_HDR; lia
              | exact (proj1 (proj2 (proj2 (proj2 IMG))))| clear - RH4 AH; unfold ZdInitHookZcUE.ZC_HDR; lia
              | exact (proj2 (proj2 (proj2 (proj2 IMG))))| clear - RB4 AH; unfold ZdInitHookZcUE.ZC_HDR; lia
              | clear - RP2''; unfold ZdInitHookZcUE.ZC_HDR; Z.div_mod_to_equations; lia| clear - RH2; unfold ZdInitHookZcUE.ZC_HDR; Z.div_mod_to_equations; lia| |].
            -  
              fold TW. unfold ZdRepU.dsk_blocks_hz, ZdRepU.sgrant_at_hz.
              change (ds_self_blk TW) with (Z.to_N n).
              change (ds_window_blk TW) with (Some (Z.to_N (ZdInitModelU.tk1 n))).
              change (ds_prev_blk TW) with (Some (Z.to_N (ZdInitModelU.tk2 n))).
              change (ds_head_blk TW) with (Some (Z.to_N (ZdInitModelU.tk3 n))).
              change (ds_pending_buf_blk TW) with (Some (Z.to_N (ZdInitModelU.tk4 n))).
              change (arr_len (ds_window TW)) with (2 * Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_prev TW)) with (Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_head TW)) with (Z.shiftl 1 (ml + 7)).
              change (arr_len (ds_pending_buf TW)) with (Z.shiftl 1 (ml + 6) * 4).
              cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
              split.
              { exists (q0, A0, req_zc 1 5968). split; [exact LKS|]. cbn [blk_addr blk_size fst snd].
                rqg; unfold ZdInitHookZcUE.ZC_HDR, DS6u.ds6u_SIZE. clear - ES. split; lia. }
              split.
              { exists (Z.to_N (ZdInitModelU.tk1 n)). split; [reflexivity|]. exists (qW, Aw, req_zc WS 2).
                rewrite TK1. split; [exact LKW|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelU.tk2 n)). split; [reflexivity|]. exists (qP, Ap, req_zc WS 2).
                rewrite TK2. split; [exact LKP|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelU.tk3 n)). split; [reflexivity|]. exists (qH, Ah, req_zc HS 2).
                rewrite TK3. split; [exact LKH|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelU.tk4 n)). split; [reflexivity|]. exists (qB, Ab, req_zc LBS 4).
                rewrite TK4. split; [exact LKB|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; clear - RQW RQH RQB WS0 HS0 LBS0; lia]. }
              {  
                intros b blk Hb Lb.
                change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks TW) with [Z.to_N n; Z.to_N (ZdInitModelU.tk1 n); Z.to_N (ZdInitModelU.tk2 n);
                                                   Z.to_N (ZdInitModelU.tk3 n); Z.to_N (ZdInitModelU.tk4 n)] in Hb.
                unfold id in BO5. destruct BO5 as (BOs & BOw & BOp & BOh & BOb).
                unfold L5 in Lb.    
                destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]].
                - rewrite LKS in Lb. injection Lb as <-. exact BOs.
                - rewrite TK1, LKW in Lb. injection Lb as <-. exact BOw.
                - rewrite TK2, LKP in Lb. injection Lb as <-. exact BOp.
                - rewrite TK3, LKH in Lb. injection Lb as <-. exact BOh.
                - rewrite TK4, LKB in Lb. injection Lb as <-. exact BOb. }
            -  
              fold TW. unfold ZdRepU.dsk_apart.
              change (arr_len (ds_window TW)) with (2 * Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_prev TW)) with (Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_head TW)) with (Z.shiftl 1 (ml + 7)).
              change (arr_len (ds_pending_buf TW)) with (Z.shiftl 1 (ml + 6) * 4).
              cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
              destruct PVBC as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)].
              2:{  
                match goal with |- ZdRepU.all_apart ((?a, ?n) :: ?r) =>
                  change (Forall (fun bk : Z * Z => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ ZdRepU.all_apart r) end.
                split.
                - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right;
                    clear - ES RA4 RW4 RP4' RH4 RB4 PF1 ATL LOSP; rqa; unfold ZdInitHookZcUE.ZC_HDR, DS6u.ds6u_SIZE in *; lia.
                - assert (NDq : List.NoDup (map blk_id NL)).
                  { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5') as ND. rewrite map_app in ND.
                    exact (NoDup_app_remove_r _ _ ND). }
                  apply NoDup_rev in NDq. rewrite NLE in NDq. cbn [map app rev blk_id fst] in NDq.
                  eapply (ZdInitLibU.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                            [(q0, A0, req_zc 1 5968); (qW, Aw, req_zc WS 2); (qP, Ap, req_zc WS 2); (qH, Ah, req_zc HS 2);
                             (qB, Ab, req_zc LBS 4)]); [exact HP5'| | exact NDq|].
                  + intros b Hb. apply in_or_app. left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; reflexivity| right]).
                  + clear - ES RQ1 RQW RQH RQB.    
                    rqa; unfold ZdInitHookZcUE.ZC_HDR, WS, HS, LBS, DS6u.ds6u_SIZE in *.
                    repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
              assert (NDp : List.NoDup (map blk_id (NL ++ [bz]))).
              { rewrite map_app. apply (ZdInitLibU.nodup_prefix_pick _ (map blk_id (LB ++ LBL))).
                - rewrite <- map_app. exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5').
                - apply in_map. in_widen Hbz. }
              apply NoDup_rev in NDp. rewrite NLE in NDp. cbn [map app rev blk_id fst] in NDp.
              eapply (ZdInitLibU.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                        [bz; (q0, A0, req_zc 1 5968); (qW, Aw, req_zc WS 2); (qP, Ap, req_zc WS 2); (qH, Ah, req_zc HS 2);
                         (qB, Ab, req_zc LBS 4)]); [exact HP5'| | exact NDp|].
              + intros b Hb. apply in_or_app. destruct Hb as [<-|Hb]; [right; exact Hbz|].
                left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; reflexivity| right]).
              + clear - ES Bz1 Bz2 RQ1 RQW RQH RQB.    
                rqa; unfold ZdInitHookZcUE.ZC_HDR, WS, HS, LBS, DS6u.ds6u_SIZE in *.
                repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
          clear IMG.
           
          assert (EIV : ZdStmt2DU.strm_ivls L5 pv TW
                        = [(pv, pv + 112); (A0, A0 + req_zc 1 5968); (Aw, Aw + req_zc WS 2); (Ap, Ap + req_zc WS 2);
                           (Ah, Ah + req_zc HS 2); (Ab, Ab + req_zc LBS 4)]).
          { unfold ZdStmt2DU.strm_ivls, ZdStmt2DU.blk_ivls, ZdStmtDU.ZSTRM_SIZE.
            change (def_blks TW) with [Z.to_N n; Z.to_N (ZdInitModelU.tk1 n); Z.to_N (ZdInitModelU.tk2 n);
                                       Z.to_N (ZdInitModelU.tk3 n); Z.to_N (ZdInitModelU.tk4 n)].
            rewrite TK1, TK2, TK3, TK4. cbn [flat_map]. unfold L5. rewrite LKS, LKW, LKP, LKH, LKB. reflexivity. }
           
          assert (SSTW : 0 <= ds_strstart TW < 2^31)
            by (change (ds_strstart TW) with (ZIface.init_u32 (ZdInitCellU.bor body0) 172 0); rewrite SS0; lia).
          eapply evt_cut.
          { eapply (ZdInitRsHzUW.resetI_hz CK AddrUS.f_zcalloc AddrUS.f_zcfree HZ zcalloc_nz zcfree_nz zc_hdr0 L5 (fun _ => None) mO FR5 fc5) with (lo := lo) (pv := pv) (z := zstrm0) (ds := TW)
              (S := S) (p := DSLayout.DSP pv (Aw + ZdInitHookZcUE.ZC_HDR) (Ap + ZdInitHookZcUE.ZC_HDR) (Ah + ZdInitHookZcUE.ZC_HDR) (Ab + ZdInitHookZcUE.ZC_HDR)) (gh := 0);
              [exact SR0| apply ZdInitOkU.twin_check| exact SSTW| | | exact CTO| exact ATL| exact PVI].
            - unfold ZdStmt2DU.zd_pre. split; [exact MIO|]. split; [exact STO|].
              split; [unfold ZdStmtDU.ZD_STACK_U; lia|]. split; [exact SP16|]. split; [exact RAE| exact FRM5].
            - unfold ZdStmt2DU.stk_apart. rewrite EIV. rqa; unfold WS, HS, LBS in *.
              repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
                clear - PVA ATL LOSP RA4 RW4 RP4' RH4 RB4; unfold id in PVA; lia. }    
          intros msR HR.
          

          rewrite (ZdReset2U.dr14_eq TW zstrm0 eq_refl) in HR.
          change (mkZCall [] 0 zstrm0) with ZdInitOkU.zc0 in HR. unfold TW in HR.
          rewrite (ZdInitOkU.reset_twin body0 bW bP bH bB _ _ _ _ _ _ _ _ _ _ _ WRR) in HR. cbv beta iota in HR.
          destruct HR as (t0r & t1r & t2r & a1r & a2r & a3r & a4r & a5r & a6r & a7r & t3r & t4r & t5r & t6r & fcr & mR
                          & EMS & FRMR & RCR & MUR & WMR & MIR & STR' & SRR).
          subst msR. apply evt_done.
           
          unfold TL, ZdInitModelU.anyd. rewrite BW, BP, BH, BB. cbn [orb replayD].
          apply implMD_ret. apply evt_done.
          unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
          apply implM_modify_ret'. apply evt_done.
          unfold ZdInitModelU.di_res. rewrite B0n. unfold ZdInitModelU.anyd. rewrite BW, BP, BH, BB. cbn [orb].
          rewrite (ZdInitOkU.di_s5_ok G0 BIT _ n _ _ ml _ st0 BW BP BH BB WRR). cbv beta iota zeta.
           
          fold TW in MUR. unfold ZdInitRsHzUW.strm_ivlsW in MUR. rewrite EIV in MUR. cbn [tl app] in MUR.
          destruct (ZdInitLibU.keep_lib st5 (NL ++ LB ++ LBL) mO mR _ errv ab _ HPO AEFO ERRO AUXO MUR WMR)
            as (AEFR & ERRR & AUXR & HPR).
          { rewrite NLE. rqa; unfold WS, HS, LBS in *.
            repeat apply Forall_cons; try apply Forall_nil.
            - destruct PVBC as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)];
                [right; exists bz; cbn [fst snd]; split; [in_widen Hbz| clear - Bz1 Bz2; lia]
                | left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia].
            - destruct PVBC as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)];
                [right; exists bz; cbn [fst snd]; split; [in_widen Hbz| clear - Bz1 Bz2; lia]
                | left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia].
            - right. exists (q0, A0, 1 * 5968). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; right; right; left; reflexivity| lia].
            - right. exists (qW, Aw, Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; right; left; reflexivity| lia].
            - right. exists (qP, Ap, Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; left; reflexivity| lia].
            - right. exists (qH, Ah, Z.shiftl 1 (ml + 7) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; left; reflexivity| lia].
            - right. exists (qB, Ab, Z.shiftl 1 (ml + 6) * 4). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; left; reflexivity| lia].
            - left. cbn [fst snd]. split; [exact ATL| exact SPAB]. }
          assert (RPR : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) mO mR).
          { eapply (ZdInitLibU.rpres_fresh st5 NL (LB ++ LBL) mO mR (bv_unsigned sp) lo);
              [exact HPO| exact MUR| exact WMR| exact ATL| lia|].
            rewrite NLE. rqa; unfold WS, HS, LBS in *.
            repeat apply Forall_cons; try apply Forall_nil.
            - left. intros a Ha. cbn [fst snd] in Ha. unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE. left. lia.
            - left. intros a Ha. cbn [fst snd] in Ha. unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE. left. lia.
            - right; right. exists (q0, A0, 1 * 5968). cbn [fst snd blk_addr blk_size].
              split; [right; right; right; right; left; reflexivity| lia].
            - right; right. exists (qW, Aw, Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; right; right; left; reflexivity| lia].
            - right; right. exists (qP, Ap, Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; right; left; reflexivity| lia].
            - right; right. exists (qH, Ah, Z.shiftl 1 (ml + 7) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; left; reflexivity| lia].
            - right; right. exists (qB, Ab, Z.shiftl 1 (ml + 6) * 4). cbn [fst snd blk_addr blk_size].
              split; [left; reflexivity| lia].
            - right; left. cbn [fst snd]. lia. }
           
          

          assert (RCE : forall c r, zr_rc (zret_of_cs c r) = r) by reflexivity.
          do 17 eexists. exists NB, NL.
          split; [rewrite !RCE; reflexivity|]. split; [exact FRMR|].
          split; [rewrite d_alloc_n_sd; reflexivity|].
          split; [rewrite d_alloc_n_sd, TK5; lia|].
          split; [intros b Hb; rewrite d_alloc_n_sd, TK5; unfold NB in Hb; apply ZdInitFailU.nb5_ids in Hb; [lia| exact AN0]|].
          split; [unfold NB; apply ZdInitFailU.nb5_nodup; try exact AN0|].
          split; [unfold NB, NL; apply ZdInitFailU.nb5_rel|].
          split; [eapply RHEAP_perm; [exact HPR| apply Permutation_app_swap_app]|].
          split; [exact SO5|].
          split; [exact AEFR|].
          split; [exact MIR|]. split; [exact STR'|]. split; [exact ERRR|]. split; [exact AUXR|].
          split; [eapply rpres_trans; [exact RP5|]; eapply rpres_trans; [exact RPO| exact RPR]|].
           
          split; [eapply Frame.wr_at_transport;
                  [eapply rw_cells_wr_at; [exact ZSO| unfold ZdInitRawHzU.zs_st_hz; simpl_sizes; lia]| exact WMR]|].
          split; [cbn [zr_rc zret_of_cs]; unfold Z_OK; lia|].
          split; [cbn [zr_rc zret_of_cs]; reflexivity|].
          destruct (ZdInitOkU.sLM_facts (G0 n) (G0 (ZdInitModelU.tk1 n)) (G0 (ZdInitModelU.tk2 n)) (G0 (ZdInitModelU.tk3 n))
                      (G0 (ZdInitModelU.tk4 n)) (Z.to_N n) (Z.to_N (ZdInitModelU.tk1 n)) (Z.to_N (ZdInitModelU.tk2 n))
                      (Z.to_N (ZdInitModelU.tk3 n)) (Z.to_N (ZdInitModelU.tk4 n)) (Deflate.cs_init (mkZCall [] 0 zstrm0))
                      (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0 _ eq_refl WRR MLR DLR
                      ltac:(lia)) as (R4 & LG & SY & GZ & DBK).
          destruct (ZdInitOkU.sLM_facts (ZdInitCellU.bor body0) (ZdInitCellU.bor bW) (ZdInitCellU.bor bP) (ZdInitCellU.bor bH) (ZdInitCellU.bor bB) (Z.to_N n)
                      (Z.to_N (ZdInitModelU.tk1 n)) (Z.to_N (ZdInitModelU.tk2 n)) (Z.to_N (ZdInitModelU.tk3 n))
                      (Z.to_N (ZdInitModelU.tk4 n)) (Deflate.cs_init ZdInitOkU.zc0) (Deflate.di_wrap wb) (Deflate.di_wb9 wb)
                      ml (Deflate.di_level level) st0 _ eq_refl WRR MLR DLR ltac:(lia)) as (_ & _ & _ & GZt & _).
          split.
          { rewrite DBK. unfold NB. rewrite ZdInitFailU.nb5_all_keys, TK1, TK2, TK3, TK4.
            change [Z.to_N n; Z.to_N (n + 1); Z.to_N (n + 2); Z.to_N (n + 3); Z.to_N (n + 4)]
              with (rev [Z.to_N (n + 4); Z.to_N (n + 3); Z.to_N (n + 2); Z.to_N (n + 1); Z.to_N n]).
            apply Permutation_rev. }
          split; [|exact GZ].
          intros HA.
          exists (DeflInitLib.sLM (ZdInitCellU.bor body0) (ZdInitCellU.bor bW) (ZdInitCellU.bor bP) (ZdInitCellU.bor bH) (ZdInitCellU.bor bB) (Z.to_N n) (Z.to_N (ZdInitModelU.tk1 n))
                    (Z.to_N (ZdInitModelU.tk2 n)) (Z.to_N (ZdInitModelU.tk3 n)) (Z.to_N (ZdInitModelU.tk4 n))
                    (Deflate.cs_init ZdInitOkU.zc0) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level)
                    st0 Z_DEFLATED).
          split; [apply ZdDeqInitU.sLM_deqs; exact WRR|].
          split; [|split; [exact R4| split; [exact LG| split; [exact SY|]]]].
          2: {  
               apply ZdRdiPostU.rdi_init; [exact WB9| exact MLR| exact DLR| exact STR| reflexivity| exact WRR|].
               rewrite DeflInitLib.strm_LM. reflexivity. }
          exists S, (DSLayout.DSP pv (Aw + ZdInitHookZcUE.ZC_HDR) (Ap + ZdInitHookZcUE.ZC_HDR) (Ah + ZdInitHookZcUE.ZC_HDR) (Ab + ZdInitHookZcUE.ZC_HDR)), 0.
          rewrite !DeflInitLib.strm_LM in SRR |- *.
          eapply srep_at_HA_hz; [exact GZt| exact SRR].
  Qed.

   
  Theorem init2_zc_ok_nb : deflateInit2_zcU_e_nb.
  Proof using CK ZAD ZAG ZFR.    
    unfold deflateInit2_zcU_e_nb.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0
      errv junk0 junk1 HP LBL0 AEF ERR BRK0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR.
    unfold ZdStmtDU.ZD_STACK_U, ZdStmtDU.ZD_TICKS, ZdStmtDU.ZSTRM_SIZE in *.
     
    assert (PVB : (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b)
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab))
      by (destruct PVBC as [(b & Hb & B1 & B2)|(F1 & F2)];
          [left; exists b; split; [exact Hb| clear - B1 B2; lia]| right; clear - F1 F2 LOSP ATL; lia]).
    match type of PVBC with ?T => change (id T) in PVBC end. match type of PVB with ?T => change (id T) in PVB end.
     
    destruct (zs_zc_lens m pv junk0 junk1 ZS) as (JL0 & JL1).
     
    assert (RQ1 : req_zc 1 5968 = 1 * 5968) by (vm_compute; reflexivity).
    

    destruct (Deflate.di_bad level Z_DEFLATED wb ml st0) eqn:DB.
    {  
      rewrite (zlogD_bad d level wb ml st0 DB).    
      unfold zliftD. apply implM_getD'.
      assert (RUN : Deflate.deflateInit2_m (hooksD req_zc G0) (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0
                      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                    = Prog.MRet ((None, zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) Z_STREAM_ERROR),
                                 mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        by (unfold Deflate.deflateInit2_m; rewrite DB; reflexivity).
      rewrite RUN. cbn [zg_log zg_tick rev]. apply implMD_bind_cps.
      destruct (ZdInitLibHzU.pv_place_hz ZcHookU.zc_X zc_X_img st (LB ++ LBL) m pv 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PVB)
        as (NHX & PVA & PVI & PVAB).
      pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
      cbn [replayD].
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdInitBadZcU.init2_bad_zc m FR fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
                  level wb ml st0 junk0 junk1); [exact MI| exact ST| lia| exact ZS| exact PV0| lia| exact PV8|
                                    | exact PVI| lia| exact LR| exact WR| exact MR| exact SR| exact DB].
        lia. }    
      intros ms1 (m1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & E1 & MI1 & ST1 & ZS1 & MU1 & WM1).
      subst ms1. apply evt_done. apply implMD_ret. apply evt_done.
      unfold Q. cbv beta. cbn [fst snd]. apply implM_modify_ret'. apply evt_done. cbv beta iota zeta.
      destruct (ZdInitLibU.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
      { constructor; [left; cbn [fst snd]; lia|].
        constructor; [|constructor; [|constructor]];
          (destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
            split; [in_widen Hb| clear - B1 B2; lia]| left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia]). }
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM|].
      split; [apply ZiCopyWalkULem.sd_alloc_n_self0|].
      split; [rewrite d_alloc_n_sd; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP1|].
      split; [reflexivity|].
      split; [exact AEF1|].
      split; [exact MI1|]. split; [exact ST1|]. split; [exact ERR1|]. split; [exact AUX1|].
      split.
      { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
        constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; left; lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; left; lia| constructor]. }
       
      split; [eapply rw_cells_wr_at; [exact ZS1| unfold ZdInitRawHzU.zs_msg0_hz; simpl_sizes; lia]|].
      split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR; lia|].
      split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [reflexivity| reflexivity]. }
    rewrite (zlogD_den d level wb ml st0 DB).    
    unfold zliftD. apply implM_getD'.
    rewrite (ZdInitModelHzU.dinit_run_r req_zc G0 (mkZCall [] 0 zstrm0) level wb ml st0 (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
    cbn [zg_log zg_tick]. rewrite rev_involutive, ZdInitModelHzU.di_log_cons_r.
    apply implMD_bind_cps.
    match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (proj1 ST) as LO0.
    destruct (ZdInitLibHzU.pv_place_hz ZcHookU.zc_X zc_X_img st (LB ++ LBL) m pv 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PVB)
      as (NHX & PVA & PVI & PVAB).
    match type of PVA with ?T => change (id T) in PVA end.    
    destruct (ZdInitRawU.di_ok_facts _ _ _ _ DB) as (MLR & STR & DLR & DWR & W15 & W8).
    assert (WB9 : 9 <= Deflate.di_wb9 wb <= 15) by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
     
    apply implM_prefix'.
    eapply (ZdInitRawZcU.init2_seg0_zc _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
              level wb ml st0 junk0 junk1 MI ST ltac:(lia) ZS PV0 ltac:(lia) PV8 ltac:(unfold id in PVA; lia) PVI
              ltac:(lia) LR WR MR SR DB).
    intros m1 jf t1' a3' a7' MI1 ST1 FR1 ZS1 MU1 WM1.
    zstep.
    apply evt_done.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; lia).
    destruct (ZdInitLibU.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
    { constructor; [left; cbn [fst snd]; lia|].
      constructor; [|constructor; [|constructor]];
        (destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
          [right; exists b; cbn [fst snd]; split; [exact Hb| clear - B1 B2; lia]| left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia]). }
    assert (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m1).
    { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
      constructor; [right; cbn [fst snd]; split; lia|].
      constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; left; lia|].
      constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; left; lia| constructor]. }
    assert (MSG1 : rw_cells psegsUS m1 (pv + 48) [C8 (Z_to_bv 64 0)]) by (apply (ZdInitLibHzU.zs_msg0_msg_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1); [exact ZS1| lia]).
     
    eapply (ZdInitHookZcUE.di_za ZAD ZAG) with (d := d) (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv).
    { unfold hook_preR. rewrite USP.
      split; [exact HP1|]. split; [exact AEF1|]. split; [exact ERR1|]. split; [exact AUX1|]. split; [exact MI1|].
      split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST1|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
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
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x16c))))
        with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x16c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -80) (ZdInitRawU.di_frame jf ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia. }
      assert (MSG2 : rw_cells psegsUS m2 (pv + 48) [C8 (Z_to_bv 64 0)]).
      { eapply rpres_rw_cells; [exact RP2| exact MSG1| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; simpl_sizes; split; [exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
        - simpl_sizes. intros a Ha. apply NHX. lia. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdInitRawU.init2_seg1_null m2 FRa fca) with (sp := sp) (lo := lo); [| lia| exact FR2].
        replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST2 by lia. exact ST2. }
      intros ms3 (E3 & ST3). subst ms3. apply evt_done.
      apply implMD_ret. apply evt_done. unfold Q. cbv beta. cbn [fst snd].
      apply implM_modify_ret'. apply evt_done.
      unfold ZdInitModelU.di_res. rewrite B0. cbv beta iota zeta.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM2|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; unfold ZdInitModelU.tk1; rewrite m32_small by lia; lia|].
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
      { eapply rpres_wr_at; [exact RP2| eapply rw_cells_wr_at; [exact ZS1| unfold ZdInitRawHzU.zs_msg0_hz; simpl_sizes; lia]| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; right; exists b; split; [exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
        - intros a Ha. apply NHX. lia. }
      split; [vm_compute; split; congruence|].
      split; [intros Ezr; vm_compute in Ezr; discriminate Ezr|]. split; [reflexivity| reflexivity].
    -  
      intros B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 bodyG
        FRM2 HP2 BRK2 SO2 BODY0 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbv iota. unfold ZdInitModelHzU.di_rest_r. cbn [app].
      rewrite USP in RP2, ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x16c))))
        with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x16c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      unfold ZdInitHookZcUE.ZC_HDR in *.
      remember (A0 + 0) as S eqn:ES.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q0, A0, req_zc 1 5968) HP2 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. rewrite ?RQ1 in RA3, RA4, RA5.
       
      match type of RA5 with ?T => change (id T) in RA5 end.
      assert (PVS0 : pv + 112 <= S \/ S + 5968 <= pv).
      { destruct PVB as [(bv & Hbv & B1 & B2)|(PF1 & PF2)];
          [| right; clear - ES RA4 PF1 ATL LOSP; rqa; lia].    
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND2. cbn [map] in ND2.
        inversion ND2 as [|? ? NIN ND2']; subst.
        assert (NE : blk_id (q0, A0, req_zc 1 5968) <> blk_id bv).
        { intros E. apply NIN. cbn [blk_id fst] in E |- *. rewrite E. apply in_map. exact Hbv. }
        destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP2 (or_introl eq_refl) (or_intror Hbv) NE) as [D|D];
          cbn [blk_addr blk_size fst snd] in D; rqa; lia. }
      match type of PVS0 with ?T => change (id T) in PVS0 end.
      assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -80) (ZdInitRawU.di_frame jf ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia. }
      assert (ZS2 : rw_cells psegsUS m2 pv (ZdInitRawHzU.zs_msg0_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1)).
      { eapply rpres_rw_cells; [exact RP2| exact ZS1| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; unfold ZdInitRawHzU.zs_msg0_hz; simpl_sizes; split; [exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
        - unfold ZdInitRawHzU.zs_msg0_hz. simpl_sizes. intros a Ha. apply NHX. lia. }
      assert (RP2' : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m2).
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }
      

      apply implM_prefix'.
      eapply (ZdInitRawU.init2_seg1a _ m2 FRa fca) with (pv := pv) (S := S); [lia| lia|].
      assert (HCB : rw_cells psegsUS m2 (bv_unsigned (Z_to_bv 64 S)) [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 5968))) bodyG])
        by (rewrite !unsigned_lit by lia; exact BODY0).
      eapply evt_cut; [eapply F_memset.memset_spec; [exact HCB | exact MI2] |].
      intros msz (t0z & t1z & t2z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & mz
                  & Ez & MUz & WMz & MIz & CBz).
      subst msz. rewrite !unsigned_lit in MUz, CBz by lia. change (0 mod 256) with 0 in CBz.
      rewrite ret_pc_even by (first [lia | reflexivity]).
      change (repeat (Z_to_bv 8 0) (Z.to_nat 5968)) with ZdInitRawU.zb14 in CBz.
       
      assert (DSz : rw_cells psegsUS mz S (ZdInitRawU.di_pieces ZdInitRawU.zb14))
        by (apply ZdInitRawU.di_pieces_split; [reflexivity| exact CBz]).
      pose proof (rw_cells_transport psegsUS _ m2 mz _ _ FR2 MUz WMz
                    ltac:(cbn [disjoint_from]; unfold ZdInitRawU.di_frame; simpl_sizes; repeat split; lia)) as FRz.
      pose proof (rw_cells_transport psegsUS _ m2 mz _ _ ZS2 MUz WMz
                    ltac:(cbn [disjoint_from]; unfold ZdInitRawHzU.zs_msg0_hz; simpl_sizes; unfold id in PVS0;
                          repeat split; lia)) as ZSz.
      assert (STz : stk psegsUS mz lo (bv_unsigned sp + -80)).
      { eapply stk_transport_disjoint;
          [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST2 | exact MUz | exact WMz |].
        cbn [disjoint_from]. repeat split; lia. }
       
      eapply (ZdInitRawHzU.init2_seg1b_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 _ mz FRa fca) with (sp := sp) (lo := lo) (pv := pv) (S := S);
        [exact MIz| exact STz| clear - LOSP; lia| exact FRz
        | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZSz| exact DSz
        | clear - MLR; lia| exact WB9| ].
      intros m3 MI3 ST3 FR3 ZS3 DS3 MU3' WM3'.
      zstep.
      apply evt_done.
       
      assert (MU3 : munch [(pv + 56, pv + 64); (S, S + 5968)] m2 m3).
      { apply (munch_trans _ m2 mz m3); [| exact MU3'].
        eapply munch_weaken; [|exact MUz]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
      pose proof (wmono_trans psegsUS m2 mz m3 WMz WM3') as WM3.
      

      remember ZdInitRawU.zb14 as body0 eqn:EB0 in *.
      assert (LEN0 : length body0 = 5968%nat) by (rewrite EB0; reflexivity).
      assert (HZ56 : ZIface.init_u64 (ZdInitCellU.bor body0) 56 0 = 0) by (rewrite EB0; vm_compute; reflexivity).
      assert (SS0 : ZIface.init_u32 (ZdInitCellU.bor body0) 172 0 = 0) by (rewrite EB0; vm_compute; reflexivity).
      clear EB0 MU3' WM3' MUz WMz MIz STz FRz ZSz DSz CBz HCB.
      clear FR1 ZS1 MSG1 RP2 BODY0.
       
      destruct (ZdInitLibU.keep_lib st2 ((q0, A0, req_zc 1 5968) :: LB ++ LBL) m2 m3 (dd_tick d) errv ab _ HP2 AEF2 ERR2 AUX2
                  MU3 WM3) as (AEF3 & ERR3 & AUX3 & HP3).
      { constructor; [|constructor; [|constructor]].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; exists b; cbn [fst snd]; split; [right; exact Hb| clear - B1 B2; lia]| left; cbn [fst snd]; clear - PF1 PF2 LOSP ATL; lia].
        - right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [left; reflexivity| lia]. }
      assert (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m3).
      { eapply rpres_trans; [exact RP2'|].
        eapply (ZdInitLibU.rpres_fresh st2 [(q0, A0, req_zc 1 5968)] (LB ++ LBL) m2 m3 (bv_unsigned sp) lo);
          [exact HP2| exact MU3| exact WM3| exact ATL| lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZcHkStmtSUW.zdcXW, ZcHkStmtSUW.gzdi_win, ZdStmtDU.ZSTRM_SIZE; left; lia|].
        constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                      split; [left; reflexivity| lia]| constructor]. }
      clear MU3 WM3 HP2 AEF2 ERR2 AUX2 RP2' FR2 ZS2.
      set (n := d_alloc_n d).
      set (BIT := aef_bit (d_sched32 d) (sched_ext (d_cfg d))).
      set (WS := Z.shiftl 1 (Deflate.di_wb9 wb)). set (HS := Z.shiftl 1 (ml + 7)). set (LBS := Z.shiftl 1 (ml + 6)).
      set (d1 := ZdInitHookZcUE.d_grant d n q0 (req_zc 1 5968)).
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
         BIT (ZdInitModelU.tk1 n) = ZdInitLibU.isnone ow -> BIT (ZdInitModelU.tk2 n) = ZdInitLibU.isnone op ->
         BIT (ZdInitModelU.tk3 n) = ZdInitLibU.isnone oh -> BIT (ZdInitModelU.tk4 n) = ZdInitLibU.isnone ob ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibU.oblkI ob (req_zc LBS 4) ++ ZdInitLibU.oblkI oh (req_zc HS 2) ++ ZdInitLibU.oblkI op (req_zc WS 2)
                    ++ ZdInitLibU.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) ->
         mem_inv psegsUS m5 -> stk psegsUS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsUS m5 RERRNO [C4 (zd_errc errv [ob; oh; op; ow])] -> rauxv_ok m5 ab ->
         rw_cells psegsUS m5 (bv_unsigned sp + -80) (ZdInitRawU.di_frame jf ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsUS m5 pv (ZdInitRawHzU.zs_st_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsUS m5 S (ZdInitRawU.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzU.oval_hz HZ ow)
                                (ZdInitLibHzU.oval_hz HZ op) (ZdInitLibHzU.oval_hz HZ oh)) ->
         ZdInitLibHzU.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzU.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibHzU.obody_hz HZ m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibHzU.obody_hz HZ m5 ob (Z.to_nat (LBS * 4)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m5 ->
         implM psegsUS (replayD raw_malloc raw_free TL
                        (ZdInitLibU.dgo (ZdInitLibU.dgo (ZdInitLibU.dgo (ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelU.tk2 n) op (req_zc WS 2)) (ZdInitModelU.tk3 n) oh (req_zc HS 2))
                           (ZdInitModelU.tk4 n) ob (req_zc LBS 4))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x268))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzU.oval_hz HZ ob))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (Deflate.di_wrap wb))
                    (Z_to_bv 64 ml) (Z_to_bv 64 (Deflate.di_wb9 wb)) s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x268))) fc5 None m5 (seg_rom psegsUS))).
      {  
        exact (init2_zc_after_b d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab
            pv level wb ml st0 errv junk0 junk1 LBL0 URO ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 IDS PV8 PV0 PVBC SR JL0 JL1 RQ1
            PVA PVI PVAB MLR STR DLR DWR WB9 m1 jf t1' a3' a7' USP B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a
            t5a t6a FRa fca m2 A0 bodyG S ES RA1 RA2 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz
            body0 m3 LEN0 HZ56 SS0 WS0 HS0 LBS0 RQW RQH RQB). }
       
      assert (AFTER_H : forall (ow op oh : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelU.tk1 n) = ZdInitLibU.isnone ow -> BIT (ZdInitModelU.tk2 n) = ZdInitLibU.isnone op ->
         BIT (ZdInitModelU.tk3 n) = ZdInitLibU.isnone oh ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibU.oblkI oh (req_zc HS 2) ++ ZdInitLibU.oblkI op (req_zc WS 2) ++ ZdInitLibU.oblkI ow (req_zc WS 2)
                    ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         ps_so st5 = ps_so st ->
         aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick d)))) ->
         mem_inv psegsUS m5 -> stk psegsUS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsUS m5 RERRNO [C4 (zd_errc errv [oh; op; ow])] -> rauxv_ok m5 ab ->
         rw_cells psegsUS m5 (bv_unsigned sp + -80) (ZdInitRawU.di_frame jf ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsUS m5 pv (ZdInitRawHzU.zs_st_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsUS m5 S (ZdInitRawU.di_s3 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzU.oval_hz HZ ow)
                                (ZdInitLibHzU.oval_hz HZ op)) ->
         ZdInitLibHzU.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzU.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibHzU.obody_hz HZ m5 oh (Z.to_nat (HS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m5 ->
         implM psegsUS (replayD raw_malloc raw_free
                        (ZdInitModelHzU.zev_of_r req_zc (BIT (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n) LBS 4 :: TL)
                        (ZdInitLibU.dgo (ZdInitLibU.dgo (ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelU.tk2 n) op (req_zc WS 2)) (ZdInitModelU.tk3 n) oh (req_zc HS 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x244))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzU.oval_hz HZ oh))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (Deflate.di_wrap wb))
                    (Z_to_bv 64 ml) (Z_to_bv 64 (Deflate.di_wb9 wb)) s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x244))) fc5 None m5 (seg_rom psegsUS))).
      { intros ow op oh st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRawHzU.init2_seg4_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibHzU.oval_hz HZ ow)
          (P := ZdInitLibHzU.oval_hz HZ op) (H := ZdInitLibHzU.oval_hz HZ oh);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST4| clear - LOSP; lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | clear - MLR; lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        set (PRE := ZdInitLibU.oblkI oh (req_zc HS 2) ++ ZdInitLibU.oblkI op (req_zc WS 2) ++ ZdInitLibU.oblkI ow (req_zc WS 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- !app_assoc; exact HP4).
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_zc 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_zc 1 5968) + blk_size (q0, A0, req_zc 1 5968))
                        [(S, S + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; rqg; lia| constructor]).
        assert (INQ : In (q0, A0, req_zc 1 5968) (PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL))
          by (apply in_or_app; right; left; reflexivity).
        destruct (ZdInitLibU.keep_lib st4 _ m4 m5 _ (zd_errc errv [oh; op; ow]) ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [exact INQ| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibU.rpres_fresh st4 (PRE ++ [(q0, A0, req_zc 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OBW5 : ZdInitLibHzU.obody_hz HZ m5 ow (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibHzU.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBW4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
          rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBP5 : ZdInitLibHzU.obody_hz HZ m5 op (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibHzU.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBP4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
          rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBH5 : ZdInitLibHzU.obody_hz HZ m5 oh (Z.to_nat (HS * 2))).
        { eapply (ZdInitLibHzU.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBH4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4.
         
        eapply (ZdInitHookZcUE.di_za ZAD ZAG) with
          (d := ZdInitLibU.dgo (ZdInitLibU.dgo (ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2)) (ZdInitModelU.tk2 n) op
                  (req_zc WS 2)) (ZdInitModelU.tk3 n) oh (req_zc HS 2))
          (dd := dd_tick (dd_tick (dd_tick (dd_tick d)))) (LB := PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := zd_errc errv [oh; op; ow]).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { exact BRK4. }
        { reflexivity. }
        { lia. }
        { lia. }
        { lia. }
        - intros BB t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x268))))
            with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x268))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_B ow op oh None st4 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzU.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzU.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s4_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [exact INQ| lia].
            * rewrite di_s4_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBW5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBP5|].
            intros q A b E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBH5|].
            intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BB q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            FRM6 HP6 BRK6 SO6 BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x268))))
            with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x268))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_B ow op oh (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzU.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzU.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s4_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [exact INQ| lia].
            * rewrite di_s4_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBW5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBP5|].
            intros q' A' b' E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBH5|].
            intros q' A' b' E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibHzU.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }
       
      assert (AFTER_P : forall (ow op : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelU.tk1 n) = ZdInitLibU.isnone ow -> BIT (ZdInitModelU.tk2 n) = ZdInitLibU.isnone op ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibU.oblkI op (req_zc WS 2) ++ ZdInitLibU.oblkI ow (req_zc WS 2)
                    ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         ps_so st5 = ps_so st ->
         aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick d))) ->
         mem_inv psegsUS m5 -> stk psegsUS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsUS m5 RERRNO [C4 (zd_errc errv [op; ow])] -> rauxv_ok m5 ab ->
         rw_cells psegsUS m5 (bv_unsigned sp + -80) (ZdInitRawU.di_frame jf ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsUS m5 pv (ZdInitRawHzU.zs_st_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsUS m5 S (ZdInitRawU.di_s2 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibHzU.oval_hz HZ ow)) ->
         ZdInitLibHzU.obody_hz HZ m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibHzU.obody_hz HZ m5 op (Z.to_nat (WS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m5 ->
         implM psegsUS (replayD raw_malloc raw_free
                        (ZdInitModelHzU.zev_of_r req_zc (BIT (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n) HS 2
                         :: ZdInitModelHzU.zev_of_r req_zc (BIT (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n) LBS 4 :: TL)
                        (ZdInitLibU.dgo (ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2))
                           (ZdInitModelU.tk2 n) op (req_zc WS 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x228))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzU.oval_hz HZ op))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (Deflate.di_wrap wb))
                    (Z_to_bv 64 ml) (Z_to_bv 64 (Deflate.di_wb9 wb)) s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x228))) fc5 None m5 (seg_rom psegsUS))).
      { intros ow op st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRawHzU.init2_seg3_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibHzU.oval_hz HZ ow)
          (P := ZdInitLibHzU.oval_hz HZ op);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST4| clear - LOSP; lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | clear - MLR; lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        set (PRE := ZdInitLibU.oblkI op (req_zc WS 2) ++ ZdInitLibU.oblkI ow (req_zc WS 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- app_assoc; exact HP4).
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_zc 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_zc 1 5968) + blk_size (q0, A0, req_zc 1 5968))
                        [(S, S + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; rqg; lia| constructor]).
        assert (INQ : In (q0, A0, req_zc 1 5968) (PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL))
          by (apply in_or_app; right; left; reflexivity).
        destruct (ZdInitLibU.keep_lib st4 _ m4 m5 _ (zd_errc errv [op; ow]) ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [exact INQ| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibU.rpres_fresh st4 (PRE ++ [(q0, A0, req_zc 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OBW5 : ZdInitLibHzU.obody_hz HZ m5 ow (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibHzU.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBW4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; left; reflexivity|].
          rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBP5 : ZdInitLibHzU.obody_hz HZ m5 op (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibHzU.obody_tr_pre_hz HZ zc_hdr0 st4 PRE); [exact HP4'| exact OBP4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia. }
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OBW4 OBP4.
         
        eapply (ZdInitHookZcUE.di_za ZAD ZAG) with
          (d := ZdInitLibU.dgo (ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2)) (ZdInitModelU.tk2 n) op (req_zc WS 2))
          (dd := dd_tick (dd_tick (dd_tick d))) (LB := PRE ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := zd_errc errv [op; ow]).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { exact BRK4. }
        { reflexivity. }
        { lia. }
        { lia. }
        { lia. }
        - intros BH t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x244))))
            with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x244))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_H ow op None st4 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- app_assoc in HP6. exact HP6.
          + exact BRK4.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzU.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzU.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s3_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [exact INQ| lia].
            * rewrite di_s3_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBW5|].
            intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBP5|].
            intros q A b E. subst op. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BH q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            FRM6 HP6 BRK6 SO6 BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x244))))
            with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x244))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_H ow op (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- app_assoc in HP6. exact HP6.
          + exact BRK6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzU.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzU.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s3_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [exact INQ| lia].
            * rewrite di_s3_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBW5|].
            intros q' A' b' E. subst ow. split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OBP5|].
            intros q' A' b' E. subst op. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            rqg; unfold ZdInitHookZcUE.ZC_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibHzU.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }
       
      assert (AFTER_W : forall (ow : option (bptr * Z * list byte)) (st4 : PState) (m4 : mem)
                 (FR4 : bvmap 5 word) (fc4 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelU.tk1 n) = ZdInitLibU.isnone ow ->
         frm0 fc4 ->
         RHEAP st4 (ZdInitLibU.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL) m4 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st4)) <> Malloc.BrkUntried ->
         ps_so st4 = ps_so st ->
         aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d)) ->
         mem_inv psegsUS m4 -> stk psegsUS m4 lo (bv_unsigned sp - 80) -> rw_cells psegsUS m4 RERRNO [C4 (zd_errc errv [ow])] -> rauxv_ok m4 ab ->
         rw_cells psegsUS m4 (bv_unsigned sp + -80) (ZdInitRawU.di_frame jf ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsUS m4 pv (ZdInitRawHzU.zs_st_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 S) ->
         rw_cells psegsUS m4 S (ZdInitRawU.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml) ->
         ZdInitLibHzU.obody_hz HZ m4 ow (Z.to_nat (WS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m4 ->
         implM psegsUS (replayD raw_malloc raw_free
                        (ZdInitModelHzU.zev_of_r req_zc (BIT (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n) WS 2
                         :: ZdInitModelHzU.zev_of_r req_zc (BIT (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n) HS 2
                         :: ZdInitModelHzU.zev_of_r req_zc (BIT (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n) LBS 4 :: TL)
                        (ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2))) st4 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x20c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibHzU.oval_hz HZ ow))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (Deflate.di_wrap wb))
                    (Z_to_bv 64 ml) (Z_to_bv 64 (Deflate.di_wb9 wb)) s8 s9 s10 s11 t3c t4c t5c t6c)
               FR4 (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x20c))) fc4 None m4 (seg_rom psegsUS))).
      { intros ow st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OB4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRawHzU.init2_seg2_hz AddrUS.f_zcalloc AddrUS.f_zcfree junk0 junk1 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibHzU.oval_hz HZ ow);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by ring; exact ST4| clear - LOSP; lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia| clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia| clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | clear - MLR; lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        destruct (ZdInitLibU.keep_lib st4 _ m4 m5 (dd_tick (dd_tick d)) (zd_errc errv [ow]) ab _ HP4 AEF4 ERR4 AUX4 MU5 WM5)
          as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_zc 1 5968). cbn [fst snd blk_addr blk_size]. rqg.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZcHkStmtSUW.zdcXW pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibU.rpres_fresh st4 (ZdInitLibU.oblkI ow (req_zc WS 2) ++ [(q0, A0, req_zc 1 5968)]) (LB ++ LBL)
                    m4 m5 (bv_unsigned sp) lo); [rewrite <- app_assoc; exact HP4| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_zc 1 5968); cbn [fst snd blk_addr blk_size]; rqg;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OB5 : ZdInitLibHzU.obody_hz HZ m5 ow (Z.to_nat (WS * 2))).
        { eapply ZdInitLibHzU.obody_tr_hz; [exact OB4| exact MU5| exact WM5|].
          intros q A b E. subst ow. cbn [ZdInitLibU.oblkI app] in HP4.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. cbn [map] in ND.
          apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
          assert (NE : blk_id (q, A, req_zc WS 2) <> blk_id (q0, A0, req_zc 1 5968))
            by (intros E; apply NI; cbn [blk_id fst] in E |- *; rewrite E; left; reflexivity).
          destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP4 (or_introl eq_refl) (or_intror (or_introl eq_refl)) NE)
            as [D|D]; cbn [blk_addr blk_size fst snd] in D; rqa; unfold ZdInitHookZcUE.ZC_HDR in *; cbn [disjoint_from];
            rewrite Z2Nat.id by lia; lia. }
        clear MU5 WM5 HP4 AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OB4.
         
        eapply (ZdInitHookZcUE.di_za ZAD ZAG) with (d := ZdInitLibU.dgo d1 (ZdInitModelU.tk1 n) ow (req_zc WS 2))
          (dd := dd_tick (dd_tick d)) (LB := ZdInitLibU.oblkI ow (req_zc WS 2) ++ (q0, A0, req_zc 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := zd_errc errv [ow]).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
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
          replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x228))))
            with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x228))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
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
            unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzU.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzU.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s2_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [apply in_or_app; right; left; reflexivity| lia].
            * rewrite di_s2_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OB5|].
            intros q A b E. subst ow. split; [left; reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; rewrite Z2Nat.id by lia; lia].
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BP q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            FRM6 HP6 BRK6 SO6 BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x228))))
            with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x228))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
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
            unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawHzU.zs_st_hz; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
            * unfold ZdInitRawHzU.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s2_size.
              cbn [blk_addr blk_size fst snd]. rqg. split; [apply in_or_app; right; left; reflexivity| lia].
            * rewrite di_s2_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
          + eapply (ZdInitLibHzU.obody_rp_hz HZ ZcHookU.zc_X zc_hdr0 zc_X_img); [exact HP5| exact RP6| exact OB5|].
            intros q' A' b' E. subst ow. split; [left; reflexivity| rqg; unfold ZdInitHookZcUE.ZC_HDR; rewrite Z2Nat.id by lia; lia].
          + cbn [ZdInitLibHzU.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }
       
      eapply (ZdInitHookZcUE.di_za ZAD ZAG) with (d := d1) (dd := dd_tick d) (LB := (q0, A0, req_zc 1 5968) :: LB ++ LBL)
        (lo := lo) (ab := ab) (errv := errv).
      { unfold hook_preR. rewrite USP.
        split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
        split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST3|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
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
        replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x20c))))
          with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x20c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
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
          unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + eapply rpres_rw_cells; [exact RP4| exact ZS3| |].
          * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; unfold ZdInitRawHzU.zs_st_hz; simpl_sizes; split; [right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
          * unfold ZdInitRawHzU.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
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
        replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x20c))))
          with (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x20c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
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
          unfold ZdInitRawU.di_frame. simpl_sizes. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + eapply rpres_rw_cells; [exact RP4| exact ZS3| |].
          * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; unfold ZdInitRawHzU.zs_st_hz; simpl_sizes; split; [right; exact Hb| clear - B1 B2; lia]| left; clear - PF1 PF2 LOSP ATL; lia].
          * unfold ZdInitRawHzU.zs_st_hz. simpl_sizes. intros a Ha. apply NHX. lia.
        + eapply rpres_rw_cells; [exact RP4| exact DS3| |].
          * right; right. exists (q0, A0, req_zc 1 5968). rewrite di_s1_size.
            cbn [blk_addr blk_size fst snd]. rqg. split; [left; reflexivity| lia].
          * rewrite di_s1_size. intros a Ha HX. apply zc_X_img in HX. try unfold id in RA5; lia.
        + cbn [ZdInitLibHzU.obody_hz]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
  Qed.

  

  Section Chains.
    Hypothesis KM : forall n, BrkKeep.brk_keeps (raw_malloc n).
    Hypothesis KF : forall p, BrkKeep.brk_keeps (raw_free p).

    Theorem init2_zc_ok_e : ZcHkStmtUEW.deflateInit2_zcU_eW.
    Proof using CK ZAD ZAG ZFR KM KF.
      pose proof init2_zc_ok_nb as HN. unfold deflateInit2_zcU_e_nb in HN. unfold ZcHkStmtUEW.deflateInit2_zcU_eW. intros.
      eapply implM_mono; [eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free KM KF); [eapply HN; eassumption | assumption] |].
      intros [[os zr] d'] st' ms' [HP HB]. cbv beta iota in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL & HP).
      exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL.
      exact (conj (proj1 HP) (conj HB (proj2 HP))).
    Qed.
  End Chains.
End Main.
