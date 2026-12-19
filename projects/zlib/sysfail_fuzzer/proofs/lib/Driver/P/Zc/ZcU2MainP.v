(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12: use the common buffer contract at the size_t entry. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Binding Width.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Link Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ZRepP U2Kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsHkP ZiStmtHkP ZiStmtHk0P ZiEndWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcStmtDP ZcC2LoopP ZcC2MainP ZcU2TopP ZcU2LoopP ZcHkStmtIP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2LiftUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2StepUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2TopModelUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2DtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2DtRunUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeqApi.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogUncompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts ZHooksSBrk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Ltac hideH H := let T := type of H in change (ZcC2MainP.hide T) in H.
Ltac unhide H X := pose proof H as X; unfold ZcC2MainP.hide in X.
 
Ltac zl := unfold Prelim.zlength, ZIface.zlength in *.
 
Ltac to_evt := match goal with |- implM _ ?C ?s ?Q _ => refine (implM_evt psegsS C s Q (fun ms => implM psegsS C s Q ms) _ _ (fun ms' H => H)) end.



Definition CAR_INIT2 : Prop :=
  forall (St : Type) (hooks : zhooks St) (zc : ZCall) (wb : Z) (st : St) (s : inflate_state) (r : ZRet) (st' : St),
    Inflate.inflateInit2_m ivar_16 hooks zc wb st = Prog.MRet ((Some s, r), st') -> InflateCarDef.CAR s.



Definition SREP_WR : Prop :=
  forall (hk : ZRepP.hook_kind) (m : mem) L HA pv z s, ZiRepP.srep_inf_h hk m L HA pv z s -> wr_at psegsS m pv 112.

 
 
Lemma u2_init_tot : forall t sc cf s r g1,
  inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS (mkG t sc cf []) = Prog.MRet ((Some s, r), g1) ->
  zs_total_out (zr_strm r) = 0.
Proof.
  intros t sc cf s r g1 E.
  change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []) in E. rewrite ZLogUncompress.inflateInit2_gh in E.
  destruct (ZLogCompress.gr t sc cf 0) as [[b g]|]; [| discriminate E].
  destruct (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [s0 z0] eqn:EI.
  injection E as -> <- <-. cbn [zret0 zr_strm].
  assert (T : zs_total_out (snd (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0))))) = 0)
    by reflexivity.
  rewrite EI in T. exact T.
Qed.

 
Lemma u2_init_dt : forall t sc cf s r g1,
  inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS (mkG t sc cf []) = Prog.MRet ((Some s, r), g1) ->
  zs_data_type (zr_strm r) = 0.
Proof.
  intros t sc cf s r g1 E.
  change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []) in E. rewrite ZLogUncompress.inflateInit2_gh in E.
  destruct (ZLogCompress.gr t sc cf 0) as [[b g]|]; [| discriminate E].
  destruct (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [s0 z0] eqn:EI.
  injection E as -> <- <-. cbn [zret0 zr_strm].
  assert (T : zs_data_type (snd (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0))))) = 0)
    by reflexivity.
  rewrite EI in T. exact T.
Qed.

 
Lemma ie_frees_perm : forall s, Permutation (ZiEndWalkP.ie_frees s) (inf_blks s).
Proof.
  intros s. unfold ZiEndWalkP.ie_frees, inf_blks, oblk.
  destruct (is_window_blk s); [apply perm_swap| apply Permutation_refl].
Qed.

 
Lemma sd_back : forall (d d2 : DS), sd_alloc_n (sd_blocks d2 (d_blocks d)) (d_alloc_n d) = d ->
  sd_blocks (sd_alloc_n (sd_blocks d2 []) (d_alloc_n d2)) ([] ++ d_blocks d) = sd_alloc_n d (d_alloc_n d2).
Proof. intros d d2 E. rewrite <- E. destruct d2; reflexivity. Qed.

 
Lemma fin_rel : forall (d d2 : DS) (n : Z) (b : list (N * (bptr * Z))),
  sd_alloc_n (sd_blocks (sd_t d2 (d_t d)) (d_blocks d)) (d_alloc_n d) = d ->
  d_t d2 = DslZlibS.zt_set_errno (d_t d) (DslZlibS.zt_errno (d_t d2)) ->
  sd_blocks (sd_alloc_n (sd_blocks d2 b) n) (d_blocks d)
  = sd_alloc_n (sd_t d (DslZlibS.zt_set_errno (d_t d) (DslZlibS.zt_errno (d_t d2)))) n.
Proof.
  intros d d2 n b E1 E2. destruct d, d2. cbv [sd_alloc_n sd_blocks sd_t] in E1, E2 |- *. cbn in E1, E2 |- *.
  injection E1; intros; subst. f_equal. exact E2.
Qed.



Lemma zliftZC_ret_g : forall {A} req garb (a : A) (d : DS) s Q ms,
  evt psegsS (Q (a, d) s) ms -> implM psegsS (ZHooksS.zliftZC raw_malloc raw_free req garb (fun _ => ZIface.sret a) d) s Q ms.
Proof.
  intros A req garb a d s Q ms H.
  apply (proj2 (ZHooksSFacts.zliftZC_implM_nodeny raw_malloc raw_free psegsS _ req garb (fun _ => ZIface.sret a) d s Q ms eq_refl)).
  exact (ZcU2TopModelUS.zliftD_ret_g psegsS raw_malloc raw_free req garb a d s Q ms H).
Qed.

Theorem u2_init_splitZ : forall dl source n (d : DS) s Q1 Q ms,
  implM psegsS (ZHooksS.zliftZC raw_malloc raw_free req_zc G0
                 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) s Q1 ms ->
  (forall a1 g1 d1 s1 ms1,
     Inflate.inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
       = Prog.MRet (a1, g1) ->
     Q1 (a1, d1) s1 ms1 -> d_alloc_n d1 = zg_tick g1 -> d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d ->
     implM psegsS (ZHooksS.zliftZC raw_malloc raw_free req_zc G0 (ZcU2TopModelUS.u2_hm2 dl source n a1) d1) s1 Q ms1) ->
  implM psegsS (ZHooksS.zliftZC raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dl source n) d) s Q ms.
Proof.
  intros dl source n d s Q1 Q ms H1 K.
  set (t := d_alloc_n d) in *. set (sc := d_sched32 d) in *. set (cf := d_cfg d) in *.
  pose proof (ZLogUncompress.inflateInit2_gh t sc cf 0 [] (mkZCall [] 0 zstrm0)) as E1.
  set (a1 := match ZLogCompress.gr t sc cf 0 with
             | Some (b, g) => let '(s0, z) := HarnessFacts.iinit_state ivar_16 g b (ZIface.zs_set_msg ZIface.MSG_NULL (ZIface.zc_strm (mkZCall [] 0 zstrm0))) in
                              (Some s0, ZIface.zret0 z Z_OK)
             | None => (None, ZIface.zret0 (ZIface.zs_set_msg ZIface.MSG_NULL (ZIface.zc_strm (mkZCall [] 0 zstrm0))) Z_MEM_ERROR)
             end) in E1.
  destruct (ZcU2TopModelUS.u2_hm2_unif dl source n a1 t sc cf 1) as (a2 & i2 & D2 & E2L).
  assert (EM : InflateHead.uncompress2_hm ivar_16 (hooksD req_zc G0) dl source n (ZLogCompress.gh t sc cf 0 [])
               = ZcU2TopModelUS.u2_hm2 dl source n a1 (hooksD req_zc G0)
                   (ZLogCompress.gh t sc cf 1 [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI])).
  { unfold InflateHead.uncompress2_hm. cbv zeta. rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). reflexivity. }
  assert (E : InflateHead.uncompress2_hm ivar_16 (hooksD req_zc G0) dl source n (mkG t sc cf [])
              = Prog.MRet (a2, mkG (ZLogCompress.tk t i2) sc cf (D2 ++ [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI]))).
  { change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []). rewrite EM. exact (E2L _). }
  assert (E2 : ZcU2TopModelUS.u2_hm2 dl source n a1 (hooksD req_zc G0)
                 (mkG (zg_tick (ZLogCompress.gh t sc cf 1 [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI])) sc cf [])
               = Prog.MRet (a2, mkG (ZLogCompress.tk t i2) sc cf D2)).
  { pose proof (E2L []) as X. rewrite app_nil_r in X. exact X. }
  pose proof (ZcU2LoopP.zliftZC_post_run req_zc G0 _ d a1
                (ZLogCompress.gh t sc cf 1 [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI]) s Q1 ms E1 H1) as H1'.
  apply (ZHooksSFacts.zliftZC_seq raw_malloc raw_free psegsS _ _ req_zc G0
           (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS)
           (ZcU2TopModelUS.u2_hm2 dl source n) (fun hk => InflateHead.uncompress2_hm ivar_16 hk dl source n) d
           a1 (ZLogCompress.gh t sc cf 1 [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI]) a2 (ZLogCompress.tk t i2) D2
           s _ Q ms E1 E E2 H1').
  intros d1 s1 ms1 (HQ & _ & Et & Es & Ec). cbn [fst snd] in Et, Es, Ec.
  exact (K a1 _ d1 s1 ms1 E1 HQ Et Es Ec).
Qed.

Theorem u2_rest_splitZ : forall dl n x (d : DS) s Q1 Q ms,
  implM psegsS (ZHooksS.zliftZC raw_malloc raw_free req_zc G0 (fun hk => Inflate.inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x))) d) s Q1 ms ->
  (forall r d1 s1 ms1, Q1 (r, d1) s1 ms1 -> evt psegsS (Q (ZcU2TopModelUS.u2_res dl n x, d1) s1) ms1) ->
  implM psegsS (ZHooksS.zliftZC raw_malloc raw_free req_zc G0 (fun hk => ZcU2TopModelUS.REST_hm dl n hk x) d) s Q ms.
Proof.
  intros dl n x d s Q1 Q ms H1 K.
  apply (ZcU2LoopP.zliftZC_ext req_zc G0 _
           (fun hk => ZIface.sbind (Inflate.inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x))) (fun _ => ZIface.sret (ZcU2TopModelUS.u2_res dl n x)))
           d s Q ms (ZcU2TopModelUS.REST_eq dl n (hooksD req_zc G0) x)).
  set (t := d_alloc_n d) in *. set (sc := d_sched32 d) in *. set (cf := d_cfg d) in *.
  destruct (ZcU2LogUS.inflateEnd_unif t sc cf (u2_s x) (mkZCall [] 0 (u2_z x)) 0) as (r1 & i1 & D1 & E1L).
  pose proof (E1L []) as E1. rewrite app_nil_r in E1.
  assert (E : ZIface.sbind (Inflate.inflateEnd_m (hooksD req_zc G0) (u2_s x) (mkZCall [] 0 (u2_z x))) (fun _ => ZIface.sret (ZcU2TopModelUS.u2_res dl n x))
                (mkG t sc cf []) = Prog.MRet (ZcU2TopModelUS.u2_res dl n x, mkG (ZLogCompress.tk t i1) sc cf ([] ++ D1))).
  { change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []). rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). reflexivity. }
  apply (ZHooksSFacts.zliftZC_seq raw_malloc raw_free psegsS _ _ req_zc G0 (fun hk => Inflate.inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x)))
           (fun _ _ => ZIface.sret (ZcU2TopModelUS.u2_res dl n x)) _ d r1 (ZLogCompress.gh t sc cf i1 D1) (ZcU2TopModelUS.u2_res dl n x)
           (ZLogCompress.tk t i1) [] s Q1 Q ms E1 E eq_refl H1).
  intros d1 s1 ms1 HQ. apply zliftZC_ret_g. exact (K r1 d1 s1 ms1 HQ).
Qed.

Section Lift.
  Context {rc : runConstT}.

   
  Lemma cur_inf : forall hk (m : mem) L HA pv z s, ZiRepP.srep_inf_h hk m L HA pv z s ->
    exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
  Proof.
    intros hk m L HA pv z s (s' & _ & S & W & h & ZS & _).
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
    exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
  Qed.

  Lemma tot_inf : forall hk (m : mem) L HA pv z s, ZiRepP.srep_inf_h hk m L HA pv z s ->
    rw_cells psegsS m (pv + AddrPS.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))].
  Proof. intros hk m L HA pv z s (s' & _ & S & W & h & ZS & _). destruct ZS as (_ & _ & _ & _ & _ & TOT & _). exact TOT. Qed.

   
  Lemma cb_split : forall (m : mem) A (n k : nat) bs, rw_cells psegsS m A [CB (k + n) bs] ->
    rw_cells psegsS m A [CB k (firstn k bs)] /\ rw_cells psegsS m (A + Z.of_nat k) [CB n (skipn k bs)].
  Proof.
    intros m A n k bs H. pose proof H as [[[WF _] _] _]. cbn [cell_wf] in WF.
    assert (H2 : rw_cells psegsS m A ([CB k (firstn k bs)] ++ [CB n (skipn k bs)])).
    { eapply rw_cells_recast; [exact H| | |].
      - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn. split; [lia|]. split; [lia| exact I].
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r, firstn_skipn. reflexivity.
      - cbn [cells_size csize app]. lia. }
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m A _ _)) in H2. cbn [cells_size csize] in H2.
    rewrite Nat.add_0_r in H2. exact H2.
  Qed.

   
  Lemma stk_rpres : forall LB SP' (X : Z -> Prop) (m m' : mem) A B, rpres LB SP' X m m' -> stk psegsS m A B -> SP' <= A ->
    (forall a, A <= a < B -> ~ X a) -> stk psegsS m' A B.
  Proof.
    intros LB SP' X m m' A B PR (H0 & H1 & H) HA NX. split; [exact H0|]. split; [exact H1|]. intros a Ha.
    destruct (H a Ha) as [W (b & R)].
    destruct (PR a ltac:(lia) ltac:(left; lia) (NX a Ha)) as [E WW].
    split; [exact (WW W)|]. exists b. unfold mrd in *. rewrite E. exact R.
  Qed.
End Lift.

Section Main.
  Context {rc : runConstT}.
   
  Hypothesis DINF : ZiStmtZcE.inflate_stmtP_zc.
  Hypothesis STUCK : ZcU2StuckU.INF_STUCK.
  Hypothesis CARI : ZcU2StepUS.CAR_INFLATE.
  Hypothesis UIINF : ZcU2StepUS.UI_INFLATE.    
  Hypothesis TOTI : ZcU2LoopP.TOT_INFLATE.
  Hypothesis U2DT : ZcU2DtRunUS.U2_DT.    
  Hypothesis CARINIT : CAR_INIT2.
  Hypothesis UIINIT : ZcU2StepUS.UI_INIT2.    
  Hypothesis SRWR : SREP_WR.
  Hypothesis INFINIT : ZcHkStmtIP.inflateInit__zcP.
  Hypothesis INFEND : ZcHkStmtIP.inflateEnd_hkP ZRepP.HK_ZC req_zc.

  

  Definition uncompress2z_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d -> rw_cells psegsS m RERRNO [C4 errv] ->
      errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t d)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + (ZcStmtDP.ZC_STACK_P - 48) <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZcStmtDP.ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegsS m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 -> 0 < src ->
      rw_cells psegsS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsS m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rw_cells psegsS m slc [C8 (Z_to_bv 64 (zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) -> rclient_range LB (bv_unsigned sp) dst dlen ->
      rclient_range LB (bv_unsigned sp) dlc 8 -> rclient_range LB (bv_unsigned sp) slc 8 ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src \/ src + zlength inb <= slc) -> (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m ->
      (dst + dlen <= AddrPS.img_lo \/ AddrPS.img_hi <= dst) -> bytes_at psegsS m (src - 4) (to_bytes [0; 0; 0; 0]) ->
      (dlc + 8 <= AddrPS.img_lo \/ AddrPS.img_hi <= dlc) -> (slc + 8 <= AddrPS.img_lo \/ AddrPS.img_hi <= slc) ->
      (src + zlength inb <= AddrPS.img_lo \/ AddrPS.img_hi <= src - 4) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> slc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegsS (ZHooksS.zliftZC raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          ZcStmtDP.zc_postu d st LB m lo ab dst dlen dlc slc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrPS.f_uncompress2_z) fc None m (seg_rom psegsS)).

  Theorem uncompress2z_proof : uncompress2z_stmtP.
  Proof using DINF STUCK CARI UIINF TOTI U2DT CARINIT UIINIT SRWR INFINIT INFEND.    
    unfold uncompress2z_stmtP.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src slc dlen inb junk errv
           HP AEF ERR EQE CBRK AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 SLC SLC8 SLC0 RSRC RDST RDLC RSLC AP1 AP2 AP3 AP4 AP5 AP6
           UR DSTIMG PAD DLCIMG SLCIMG SRCIMG DSTAB DLCAB SLCAB SRCAB.
    hideH AP1. hideH AP2. hideH AP3. hideH AP4. hideH AP5. hideH AP6. hideH DSTIMG. hideH DLCIMG. hideH SLCIMG. hideH SRCIMG.
    unfold ZcStmtDP.ZC_STACK_P, ZcStmtDP.ZC_TICKS in *.
    pose proof (@ATOP_lo rc) as AL.
    assert (LI : 0 <= zlength inb) by apply zlength_nonneg.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo (src - 4) (zlength inb + 4) HP RSRC ltac:(lia) ATL ltac:(lia))
      as (SSIDE & SRC4).
    replace (src - 4 + (zlength inb + 4)) with (src + zlength inb) in SSIDE by ring.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo dst dlen HP RDST ltac:(lia) ATL ltac:(lia)) as (DSIDE & _).
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(lia)) as (DLSIDE & DLC0).
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo slc 8 HP RSLC ltac:(lia) ATL ltac:(lia)) as (SLSIDE & _).
    hideH SSIDE. hideH DSIDE. hideH DLSIDE. hideH SLSIDE.
     
    destruct (ZcU2TopModelUS.u2_hm_frees dlen inb (zlength inb) (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (aR & gR & E & HF).
    apply (ZHooksSFacts.zliftZC_tbl raw_malloc raw_free psegsS _ req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb))
             d aR gR st _ _ E HF).
    match goal with |- implM _ _ _ ?Q _ => set (QT := Q) end.
     
    to_evt.
    unhide DLSIDE DLS. unhide SLSIDE SLS. unhide AP6 A6.
    apply (ZcU2TopP.u2_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             lo dst dlc src slc dlen (zlength inb) MI ST ltac:(LiaFastL.alia) SP16 ltac:(LiaFastL.alia) DLC DLC0 ltac:(LiaFastL.alia) DLS ltac:(LiaFastL.alia)
             SLC SLC0 ltac:(LiaFastL.alia) SLS ltac:(clear - A6; lia) ltac:(LiaFastL.alia) ltac:(LiaFastL.alia) ltac:(LiaFastL.alia)).
    clear DLS SLS A6.
    intros m1 j1 j2 a3v MI1 ST1 FR1 DLC1 SLC1 MU1 WM1. apply evt_done.
    set (SP := bv_unsigned sp + -160) in *.
    assert (HSP : SP + 160 = bv_unsigned sp) by (unfold SP; ring).
    clearbody SP.
    assert (SPM : SP mod 16 = 0) by (clear - HSP SP16; Z.div_mod_to_equations; lia).
    assert (SPB : AddrPS.img_hi < ATOP /\ ATOP <= lo /\ lo + 32560 <= SP /\ SP + 160 = bv_unsigned sp /\ bv_unsigned sp <= ab
                  /\ ab <= 2^47) by (clear - AL ATL LOSP HSP SPAB AB; lia).
    assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; clear - SPB; lia).
     
    assert (MU1' : munch [(SP, bv_unsigned sp); (dlc, dlc + 8)] m m1)
      by (eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; clear; intros; lia).
    clear MU1. rename MU1' into MU1.
     
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m1 (SP) [C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1;
                    C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j2] _)) in FR1.
    destruct FR1 as [ZS1 SAV1]. cbn [cells_size csize] in SAV1.
    replace (SP + Z.of_nat (8 + (4 + (52 + (8 + (8 + (8 + (24 + 0)))))))) with (SP + 112) in SAV1 by lia.
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegsS m1 (SP) [C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0)]
                  [CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j2]) ZS1) as [CI1 _].
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m1 (SP) [C8 (Z_to_bv 64 src)] [C4 (Z_to_bv 64 0)])) in CI1.
    destruct CI1 as [NI1 AI1]. cbn [cells_size csize] in AI1. replace (SP + Z.of_nat (8 + 0)) with (SP + 8) in AI1 by lia.
     
    assert (W1OUT : ZcC2LoopP.wout [(SP, bv_unsigned sp); (dlc, dlc + 8)]).
    { unfold ZcC2LoopP.wout. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [right; clear - SPB; lia| exact DLCIMG]. }
    assert (HP1 : RHEAP st (LB ++ []) m1).
    { rewrite app_nil_r. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|].
      constructor; [| constructor; [| constructor]].
      - left. cbn [fst]. clear - SPB; lia.
      - exact (@ZcC2MainP.rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(clear - SPB; lia)). }
    assert (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m1 (sd_blocks d [])).
    { apply (ZcC2MainP.aef_cells_eqd m1 d); [exact (ZcC2LoopP.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT)| apply ZcC2MainP.sdb_sched
      | apply ZcC2MainP.sdb_alloc| apply ZcC2MainP.sdb_cfg]. }
    assert (UR1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m1) by exact (ZcC2LoopP.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegsS m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL. unhide DLCIMG DI.
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; (split; [lia|]); [right; clear - SPB; lia| clear - DI; lia]. }
     
    assert (DST1 : rw_cells psegsS m1 dst [CB (Z.to_nat dlen) junk]).
    { unhide DSIDE DS'. unhide AP2 A2.
      eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopP.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; [clear - DS' SPB; lia| clear - A2; lia]. }
    assert (INB1 : bytes_at psegsS m1 src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map. unhide SSIDE SS. unhide AP3 A3.
      apply ZcC2LoopP.Forall_disjoint. unfold zlength in SS, A3.
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - SS A3 SPB; lia. }
    assert (PAD1 : bytes_at psegsS m1 (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [exact PAD| exact MU1|]. cbn [to_bytes map length]. change (Z.of_nat 4) with 4.
      unhide SSIDE SS. unhide AP3 A3.
      apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - SS A3 SPB LI; lia. }
    assert (R01 : rpres LB (bv_unsigned sp) (ZcStmtDP.zcX dst dlen dlc slc) m m1).
    { apply (ZcC2MainP.rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| split; [| exact I]].
      - intros Hin. exact (ZcC2MainP.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(clear - Hin SPB; lia) HC).
      - intros Hin. apply NX. unfold ZcStmtDP.zcX. right; left. exact Hin. }
     
    pose proof (INFINIT (sd_blocks d []) st LB [] ZcU2LoopP.HA0 m1 (Z_to_bv 64 (addr! (AddrPS.f_uncompress2_z + 0x7c))) (Z_to_bv 64 SP)
                  gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a3v a4 a5 a6 a7 (Z_to_bv 64 dst) (Z_to_bv 64 (zlength inb))
                  (Z_to_bv 64 dlen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab (SP) errv (Z_to_bv 64 src) j1 j2) as H1.
    rewrite !unsigned_lit in H1 by lia.
    rewrite ZcLift.d_blocks_sdb, ZcC2MainP.sdb_sched, ZcC2MainP.sdb_alloc, ZcC2MainP.sdb_cfg in H1.
    assert (PLC : (exists b, In b (LB ++ []) /\ blk_addr b <= SP /\ SP + ZiStmtDP.ZSTRM_SIZE' <= blk_addr b + blk_size b)
                  \/ (SP <= SP /\ SP + ZiStmtDP.ZSTRM_SIZE' <= ab)) by (right; unfold ZiStmtDP.ZSTRM_SIZE'; clear - SPB; lia).
    assert (EQE1 : errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t (sd_blocks d [])))) by (rewrite EQE; destruct d; reflexivity).
    specialize (H1 HP1 I AEF1 ERR1 EQE1 CBRK AUX1 MI1 UR1 ST1 ATL ltac:(unfold ZiStmtDP.ZI_STACK_P; clear - SPB; lia) ltac:(clear - SPB; lia) AB
                   SPM TP eq_refl FRM DS32 DAN ltac:(unfold ZiStmtDP.ZI_TICKS; clear - DAT; lia) DCF (ids_ok_nil _) ZS1
                   ltac:(clear - SPM; Z.div_mod_to_equations; lia) ltac:(clear - SPB; lia) PLC
                   ltac:(unfold ZiStmtDP.ZSTRM_SIZE'; clear - SPB; lia)).
    clear PLC.
    match type of H1 with implM _ _ _ ?Q _ => set (Q1 := Q) in H1 end.
    change (Z_to_bv 64 ZiStmtDP.P_ZLIB_VERSION_STR') with (Z_to_bv 64 AddrPS.d_lit_zlib_version) in H1.
    change (Z_to_bv 64 ZiStmtDP.ZSTRM_SIZE') with (Z_to_bv 64 112) in H1.
    change (Z_to_bv 64 ZiStmt2DP.P_INFLATEINIT_) with (Z_to_bv 64 AddrPS.f_inflateInit_) in H1.
    apply (u2_init_splitZ dlen inb (zlength inb) (sd_blocks d []) st Q1 QT _ H1).
    intros a1 g1 d1 stS ms1 E1 POST1 Et Es Ec.
    rewrite ZcC2MainP.sdb_alloc, ZcC2MainP.sdb_sched, ZcC2MainP.sdb_cfg in E1.
    rewrite ZcC2MainP.sdb_sched in Es. rewrite ZcC2MainP.sdb_cfg in Ec.
     
    assert (NZI : forall A n, (bv_unsigned sp <= A \/ A + n <= lo \/ A + n <= SP + 12 \/ SP + 112 <= A) ->
                    (A + n <= AddrPS.img_lo \/ AddrPS.img_hi <= A) ->
                    forall a, A <= a < A + n -> ~ ZcHkStmtIP.ziicX (SP) a).
    { intros A n H Him a Ha. unfold ZcHkStmtIP.ziicX, ZiStmtDP.ZSTRM_SIZE', ZiStmtHkP.zc_X, PAEF_BLOCK.
      clear - H Him Ha SPB. intros [X|X]; lia. }
    assert (SAV2G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIP.ziicX (SP)) m1 m2 ->
                      rw_cells psegsS m2 (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { intros m2 PR2. eapply rpres_rw_cells; [exact PR2| exact SAV1| left; clear - SPB; lia|]. cbn [cells_size csize].
      apply NZI; [right; right; right; lia| right; clear - SPB; lia]. }
    assert (R12G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIP.ziicX (SP)) m1 m2 ->
                     rpres LB (bv_unsigned sp) (ZcStmtDP.zcX dst dlen dlc slc) m1 m2).
    { intros m2 PR2. eapply ZcC2MainP.rpres_restrict.
      - eapply rpres_weaken; [exact PR2| clear - SPB; lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Xa; exact Xa].
      - intros a Ha HC Xa. unfold ZcHkStmtIP.ziicX in Xa. destruct Xa as [Xa|Xa].
        + exfalso. unfold ZiStmtDP.ZSTRM_SIZE' in Xa.
          exact (ZcC2MainP.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(clear - Xa SPB; lia) HC).
        + unfold ZcStmtDP.zcX. right; right; right. unfold ZiStmtHkP.zc_X in Xa. exact Xa. }
    unhide DSIDE DS'. unhide DSTIMG DI'. unhide DLSIDE DLS. unhide DLCIMG DLI. unhide SLSIDE SLS. unhide SLCIMG SLI.
    unhide SSIDE SS. unhide SRCIMG SI.
    assert (DST2G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIP.ziicX (SP)) m1 m2 ->
                      rw_cells psegsS m2 dst [CB (Z.to_nat dlen) junk]).
    { intros m2 PR2. eapply rpres_rw_cells; [exact PR2| exact DST1| |]; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia.
      - apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ RDST). clear - SPB; lia.
      - apply NZI; [clear - DS'; lia| exact DI']. }
    assert (DLC2G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIP.ziicX (SP)) m1 m2 ->
                      rw_cells psegsS m2 dlc [C8 (Z_to_bv 64 dlen)]).
    { intros m2 PR2. eapply rpres_rw_cells; [exact PR2| exact DLC1| |]; cbn [cells_size csize].
      - apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ RDLC). clear - SPB; lia.
      - apply NZI; [clear - DLS; lia| exact DLI]. }
    assert (SLC2G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIP.ziicX (SP)) m1 m2 ->
                      rw_cells psegsS m2 slc [C8 (Z_to_bv 64 (zlength inb))]).
    { intros m2 PR2. eapply rpres_rw_cells; [exact PR2| exact SLC1| |]; cbn [cells_size csize].
      - apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ RSLC). clear - SPB; lia.
      - apply NZI; [clear - SLS; lia| exact SLI]. }
    destruct a1 as [[s|] r].
    2: {  
      unfold Q1 in POST1. cbv beta iota in POST1.
       
      destruct POST1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                         & nb & NL & -> & FRM' & ED1 & EOR1 & TK1 & _ & _ & _ & HP2 & CB2 & SO2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & PR2 & WR2
                         & RCR2 & RC1 & -> & ->).
      unfold ZcU2TopModelUS.u2_hm2. cbv beta iota.
      apply zliftZC_ret_g. ret_pc_lits.
      pose proof (SAV2G m2 PR2) as SAV2.
      apply (ZcU2TopP.u2_fail _ m2 FR' fc' _ gp tp t0' t1' t2' _ _ a1' a2' a3' a4' a5' a6' a7' _ _ _ s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
               ra s0 s1 s2 s3 s4 SP (zr_rc r) SAV2 ltac:(clear - SPB; lia) ltac:(clear - SPB; lia) RCR2
               ltac:(unfold Z_OK in RC1; exact RC1)).
      apply evt_done. unfold QT. cbv beta iota. unfold ZcStmtDP.zc_postu. cbn [fst snd].
      rewrite HSP, Z_to_bv_bv_unsigned.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m2, junk.
      split; [reflexivity|]. split; [exact FRM'|].
      split; [rewrite !app_nil_r in HP2; exact HP2|]. split; [exact CB2|]. split; [exact SO2|].
      split; [rewrite ED1; destruct d; reflexivity|].
      split; [rewrite ED1; destruct d; exact EOR1|].
      split; [rewrite ZcC2MainP.sdb_alloc; unfold ZiStmtDP.ZI_TICKS, ZcStmtDP.ZC_TICKS in *; clear - TK1; lia|].
      split; [apply (ZcC2MainP.aef_cells_eqd m2 d1); [exact AEF2| apply ZcC2MainP.sdb_sched| apply ZcC2MainP.sdb_alloc
             | apply ZcC2MainP.sdb_cfg]|].
      split; [exact MI2|].
      split.
      { pose proof (ZcC2MainP.stk_of_wr_at_above m2 _ _ WR2 ltac:(clear - SPB; lia) ltac:(unfold ZiStmtDP.ZSTRM_SIZE'; lia)) as SB.
        pose proof (stk_of_rw_cells psegsS m2 _ _ SAV2) as SC. cbn [cells_size csize] in SC.
        unfold ZiStmtDP.ZSTRM_SIZE' in SB.
        replace (SP + 112) with (SP + 112) in SB by lia.
        replace (SP + 112 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in SC
          by (first [solve [clear - HSP; lia] | lia]).
        exact (stk_merge psegsS m2 lo SP (bv_unsigned sp) ST2
                 (stk_merge psegsS m2 SP (SP + 112) (bv_unsigned sp) SB SC ltac:(lia)) ltac:(lia)). }
      split; [exact ERR2|]. split; [exact AUX2|].
      split; [replace (zlength (@nil Z)) with 0 by reflexivity; clear - DL; lia|]. split; [constructor|].
      split.
      { pose proof (DST2G m2 PR2) as DST2.
        replace (zlength (@nil Z)) with 0 by reflexivity. rewrite Z.sub_0_r.
        eapply rw_cells_recast; [exact DST2| | |].
        - destruct DST2 as [[W _] _]. split; [cbn; reflexivity|]. exact W.
        - cbn. reflexivity.
        - cbn. reflexivity. }
      split; [exact (DLC2G m2 PR2)|].
      split; [intros _; exact (SLC2G m2 PR2)|].
      split; [eapply rpres_trans; [exact R01| exact (R12G m2 PR2)]|].
      split; [exact RCR2|]. split; [intros C; exfalso; exact (RC1 C)|]. split; [clear - DL; lia|]. clear - LI INL; lia. }
     
    unfold Q1 in POST1. cbv beta iota in POST1.
     
    destruct POST1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                       & nb & NL & -> & FRM' & ED1 & EOR1 & TK1 & IDN & NDN & LBR1 & HP2 & CB2 & SO2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & PR2 & WR2
                       & RCR2 & RC0 & PERM & SREP & HD0).
    set (errv' := Z_to_bv 64 (DslZlibS.zt_errno (d_t d1))) in ERR2.
    rewrite !app_nil_r in HP2, SREP, ED1. repeat rewrite app_nil_r in SREP.
    destruct (ZcU2TopModelUS.u2_init_run _ _ _ _ _ _ E1) as (JS & WIN & TK & _).
    pose proof (CARINIT _ _ _ _ _ _ _ _ E1) as CR0. pose proof (UIINIT _ _ _ _ _ _ _ _ E1) as UI0.
    pose proof (u2_init_tot _ _ _ _ _ _ E1) as TOT0.
    assert (DB1 : d_blocks d1 = nb) by (rewrite ED1, ZcC2MainP.sda_blocks, ZcLift.d_blocks_sdb; reflexivity).
    assert (TK1' : d_alloc_n d1 = d_alloc_n d + 1).
    { rewrite Et, TK. apply ZcU2StepUS.ticks1; clear - DAN DAT; lia. }
    unfold ZcU2TopModelUS.u2_hm2. cbv beta iota.
     
    rewrite RC0. change (Z_to_bv 64 Z_OK) with (Z_to_bv 64 0). ret_pc_lits.
    to_evt.
    destruct (cur_inf _ _ _ _ _ _ _ SREP) as (ni & ai & no & ao & (CNI2 & CAI2 & CNO2 & CAO2)).
    replace (SP + AddrPS.o_z_stream__next_out) with (SP + 24) in CNO2 by lia.
    replace (SP + AddrPS.o_z_stream__avail_out) with (SP + 32) in CAO2 by lia.
    apply (ZcU2TopP.u2_ok0 _ m2 FR' fc' _ gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' no ao
             SP dlc slc dst (zlength inb) dlen MI2 CNO2 CAO2 ltac:(clear - DST0 DSTAB AB DL; lia) ltac:(clear - DL; lia)).
    intros m3 a0'' a1'' MI3 MU3 WM3 CNO3 CAO3. apply evt_done.
     
    assert (W3OUT : ZcC2LoopP.wout [(SP + 24, SP + 36)]).
    { unfold ZcC2LoopP.wout. constructor; [cbn [fst snd]; right; clear - SPB; lia| constructor]. }
    assert (W3D : forall A n, (bv_unsigned sp <= A \/ A + n <= SP + 24 \/ SP + 36 <= A) -> disjoint_from [(SP + 24, SP + 36)] A n).
    { intros A n HA0. apply ZcC2LoopP.Forall_disjoint. constructor; [cbn [fst snd]; clear - HA0 SPB; lia| constructor]. }
    assert (NIC3 : rw_cells psegsS m3 (SP) [C8 (Z_to_bv 64 src)]).
    { eapply rw_cells_transport; [| exact MU3| exact WM3| apply W3D; cbn [cells_size csize]; clear; lia].
      eapply rpres_rw_cells; [exact PR2| exact NI1| left; clear - SPB; lia|]. cbn [cells_size csize].
      apply NZI; [right; right; left; clear; lia| right; clear - SPB; lia]. }
    assert (AIC3 : rw_cells psegsS m3 (SP + 8) [C4 (Z_to_bv 64 0)]).
    { eapply rw_cells_transport; [| exact MU3| exact WM3| apply W3D; cbn [cells_size csize]; clear; lia].
      eapply rpres_rw_cells; [exact PR2| exact AI1| left; clear - SPB; lia|]. cbn [cells_size csize].
      apply NZI; [right; right; left; clear; lia| right; clear - SPB; lia]. }
    assert (CUR3 : zi_cursors m3 (SP) src 0 dst 0).
    { unfold zi_cursors. replace (SP + AddrPS.o_z_stream__next_in) with (SP) by lia.
      replace (SP + AddrPS.o_z_stream__avail_in) with (SP + 8) by lia.
      replace (SP + AddrPS.o_z_stream__next_out) with (SP + 24) by lia.
      replace (SP + AddrPS.o_z_stream__avail_out) with (SP + 32) by lia.
      exact (conj NIC3 (conj AIC3 (conj CNO3 CAO3))). }
    set (z1 := zr_strm r) in *.
    assert (SR3 : ZiRepP.srep_inf_h ZRepP.HK_ZC m3 (bmap (d_blocks d1) NL) ZcU2LoopP.HA0 (SP) z1 s).
    { rewrite DB1. apply (ZiLawsHkP.curi_hkP ZRepP.HK_ZC m2 m3 _ _ _ _ _ ltac:(cbv; discriminate) SREP).
      - intros a Ha. apply MU3.
        assert (AR : 0 <= a < 2^47 /\ ~ (SP + 24 <= a < SP + 36)).
        { destruct Ha as [[HS HC]|(b & blk & _ & Hb & Hr)].
          - unfold fp_strm in HS. unfold ZRepLawsP.cur_ivlP in HC.
            match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
            clear - HS HC SPB. lia.
          - pose proof (bmap_In _ _ _ _ Hb) as IX. assert (IX' : In blk (LB ++ NL)) by (apply in_or_app; right; exact IX).
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP2 IX') as (R1 & _ & _ & R4 & _).
            clear - Hr R1 R4 SPB AL. lia. }
        rewrite wa_unsigned by (clear - AR; lia). cbn [outside]. clear - AR. tauto.
      - exists (Z_to_bv 64 src), (Z_to_bv 64 0), (Z_to_bv 64 dst), (Z_to_bv 64 0). exact CUR3. }
    assert (SAV3 : rw_cells psegsS m3 (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_transport; [exact (SAV2G m2 PR2)| exact MU3| exact WM3|]. apply W3D. cbn [cells_size csize]. clear; lia. }
    assert (DLC3 : rw_cells psegsS m3 dlc [C8 (Z_to_bv 64 dlen)]).
    { eapply rw_cells_transport; [exact (DLC2G m2 PR2)| exact MU3| exact WM3|]. apply W3D. cbn [cells_size csize].
      clear - DLS SPB; lia. }
    assert (SLC3 : rw_cells psegsS m3 slc [C8 (Z_to_bv 64 (zlength inb))]).
    { eapply rw_cells_transport; [exact (SLC2G m2 PR2)| exact MU3| exact WM3|]. apply W3D. cbn [cells_size csize].
      clear - SLS SPB; lia. }
    assert (INB3 : bytes_at psegsS m3 src (to_bytes inb)).
    { eapply bytes_at_transport; [| exact MU3|].
      - eapply rpres_bytes_at; [exact PR2| exact INB1| |]; unfold to_bytes; rewrite length_map.
        + pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ 4 (zlength inb) RSRC ltac:(clear; lia) LI ltac:(clear; lia)) as R.
          replace (src - 4 + 4) with src in R by ring. unfold zlength in R. apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ R).
          clear - SPB; lia.
        + apply NZI; [unfold zlength in SS; clear - SS SPB; lia| unfold zlength in SI; clear - SI; lia].
      - apply W3D. unfold to_bytes. rewrite length_map. unfold zlength in SS. clear - SS SPB; lia. }
    assert (PAD3 : bytes_at psegsS m3 (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [| exact MU3|].
      - eapply rpres_bytes_at; [exact PR2| exact PAD1| |]; cbn [to_bytes map length]; change (Z.of_nat 4) with 4.
        + pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ 0 4 RSRC ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - LI; lia)) as R.
          rewrite Z.add_0_r in R. apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ R). clear - SPB; lia.
        + apply NZI; [clear - SS SPB LI; lia| clear - SI LI; lia].
      - apply W3D. cbn [to_bytes map length]. change (Z.of_nat 4) with 4. clear - SS SPB LI; lia. }
    assert (UR2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m2).
    { apply (ZcC2MainP.urelro_rpres _ _ _ m1 m2 UR1 PR2). intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.PRELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.PRELRO_HI in Ha.
      unfold ZcHkStmtIP.ziicX, ZiStmtDP.ZSTRM_SIZE', ZiStmtHkP.zc_X, PAEF_BLOCK. clear - Ha SPB. intros [X|X]; lia. }
    assert (UR3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m3) by exact (ZcC2LoopP.urelro_frame_out m2 m3 _ UR2 MU3 W3OUT).
    assert (HP3 : RHEAP stS (LB ++ NL) m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|].
      constructor; [left; cbn [fst]; clear - SPB; lia| constructor]. }
    assert (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 d1) by exact (ZcC2LoopP.aef_cells_frame_out m2 m3 _ d1 AEF2 MU3 WM3 W3OUT).
    assert (ERR3 : rw_cells psegsS m3 RERRNO [C4 errv']).
    { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX3 : rauxv_ok m3 ab).
    { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
      apply Forall_cons; [cbn [fst snd]; split; [clear - SPB; lia| right; clear - SPB; lia]| apply Forall_nil]. }
    assert (ST3 : stk psegsS m3 lo SP) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.U2Kit.stk_wmono m2 m3 lo SP ST2 ltac:(clear - SPB; lia) WM3).
    assert (R23 : rpres LB (bv_unsigned sp) (ZcStmtDP.zcX dst dlen dlc slc) m2 m3).
    { apply (ZcC2MainP.rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. cbn [outside].
      split; [| exact I]. intros Hin. exact (ZcC2MainP.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(clear - Hin SPB; lia) HC). }
    assert (OUT3 : exists jo, rw_cells psegsS m3 dst [CB (Z.to_nat dlen) jo]).
    { exists junk. eapply rw_cells_transport; [exact (DST2G m2 PR2)| exact MU3| exact WM3|]. apply W3D.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. clear - DS' SPB; lia. }
    destruct OUT3 as (jo & OUT3).
    assert (DSP : rw_cells psegsS m3 dst ([CB 0 []] ++ [CB (Z.to_nat dlen) jo])).
    { eapply rw_cells_recast; [exact OUT3| | |].
      - destruct OUT3 as [[W _] _]. split; [cbn; reflexivity|]. exact W.
      - cbn. reflexivity.
      - cbn. reflexivity. }
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m3 dst _ _)) in DSP. destruct DSP as [DS0 DS1].
    cbn [cells_size csize] in DS1. change (dst + Z.of_nat (0 + 0)) with (dst + 0) in DS1. rewrite Z.add_0_r in DS1.
     
    assert (HOUT : ZcC2MainP.hide (dst = dst /\ dlen = dlen)) by (unfold ZcC2MainP.hide; split; reflexivity).
    assert (T0R : 0 <= d_alloc_n d /\ d_alloc_n d + 5 < 2^31) by (clear - DAN DAT; lia).
    pose proof (ZcU2StepUS.u2_init inb dlen (d_alloc_n d) (is_self_blk s) DL T0R s z1 JS CR0 UI0 WIN) as X0.
    cbv zeta in X0. destruct X0 as (BK0 & PRM0 & MD0 & TK0 & M0).
    refine (ZcU2LoopP.u2_loop DINF STUCK CARI UIINF TOTI _ (ZcU2TopModelUS.REST_hm dlen (zlength inb))
              (ZcU2TopModelUS.RU_hm dlen (zlength inb))
              inb src dst dlen dlc slc dst dlen LB lo SP (bv_unsigned sp) ab m (d_alloc_n d) (d_sched32 d) (d_cfg d) st (is_self_blk s)
              gp tp s4 s3 s2 s1 s0 ra d
              HSP ATL LOSP SPM SPAB AB TP T0R DS32 DCF INBB INL RSRC SSIDE SRCIMG HOUT DL DST0 RDST DSIDE DSTIMG DSTAB SRCAB
              AP1
              RDLC RSLC DLSIDE SLSIDE DLCIMG SLCIMG AP2 AP4
              (Z.to_nat (dlen + zlength inb + 4)) QT (dlen + zlength inb + 4) (mkU2 s z1 (zlength inb) dlen 0 0 0 [] Z_OK)
              d1 stS NL errv' m3 FR' fc' (Z_to_bv 64 (addr! (AddrPS.f_uncompress2_z + 0x7c))) t0' t1' t2' a0'' a1'' a2' a3' a4'
              a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' _ _ BK0 PRM0 MD0 _ _ FRM' _).
    - rewrite M0. clear - DL LI. zl. lia.
    - rewrite Z2Nat.id by (clear - DL LI; lia). lia.
    - rewrite TK1'. exact TK0.
    - unfold ZcU2LoopP.u2_mem. cbn [u2_s u2_z u2_in_pos u2_avail_in u2_avail_out].
      replace (ZcU2StepUS.u2_out (mkU2 s z1 (zlength inb) dlen 0 0 0 [] Z_OK)) with (@nil Z) by reflexivity.
      replace (zlength (@nil Z)) with 0 by reflexivity. rewrite !Z.add_0_r, Z.sub_0_r.
      refine (conj SR3 (conj CUR3 (conj DS0 (conj (ex_intro _ jo DS1) (conj MI3 (conj ST3 (conj UR3 (conj INB3 (conj PAD3
                (conj SAV3 (conj DLC3 (conj SLC3 (conj HP3 _))))))))))))).
      split; [rewrite DB1; exact LBR1|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|].
      split; [rewrite DB1, TK1'; rewrite <- (app_nil_r nb);
              exact (ZcU2LoopP.ids_ok_grant nb [] (d_alloc_n d) (d_alloc_n d + 1) (ids_ok_nil _) ltac:(lia)
                       ltac:(rewrite <- TK1'; exact IDN) NDN)|].
      split; [rewrite Es; reflexivity|]. split; [rewrite Ec; reflexivity|].
      split; [rewrite ED1; destruct d; reflexivity|]. split; [exact SO2|].
      split; [exact TOT0|]. split; [rewrite DB1; exact PERM|].
       
      split; [| split; [reflexivity|]; split; [exact CB2|]; split;
                [rewrite ED1 at 1; destruct d; reflexivity| destruct d; exact EOR1]].
      eapply rpres_trans; [exact R01|]. eapply rpres_trans; [exact (R12G m2 PR2)| exact R23].
    -  
      unfold ZcU2LoopP.u2_X.
      intros y d2 st2 LBL2 errv2 m4 F4 fc4 ra4 q04 t14 t24 a14 a24 a34 a44 a54 a64 a74 t34 t44 t54 t64
             BKY MDLY TKY ERRY ERNG MMY FRMY.
      hideH DS'. hideH DI'. hideH DLS. hideH DLI. hideH SLS. hideH SLI. hideH SS. hideH SI.
      destruct MMY as (SRY & CURY & OPREY & (junkY & ORY) & MIY & STY & URY & INBY & PADY & FRRY & DLCY & SLCY & HPY
                       & LRY & AEFY & ERRvY & AUXY & IDSY & DSCY & DCFY & DFRY & SOY & TOTY & PBLY & PRY
                       & EQEY & CBKY & DTEY & EORY).
      pose proof BKY as (BY1 & BY2 & BY3 & BY4 & BY5 & BY6 & BY7 & BY8 & BY9 & BY10).
      assert (ZOY : 0 <= zlength (ZcU2StepUS.u2_out y)) by apply zlength_nonneg.
      pose proof (ZcU2LoopP.srep_zrngP _ _ _ _ _ _ _ SRY) as (ZR1 & ZR2 & ZR3 & ZR4).
      pose proof CURY as (CNIY & CAIY & CNOY & CAOY).
      pose proof CAIY as CAI4. replace (SP + AddrPS.o_z_stream__avail_in) with (SP + 8) in CAI4 by lia.
      pose proof CAOY as CAO4. replace (SP + AddrPS.o_z_stream__avail_out) with (SP + 32) in CAO4 by lia.
      pose proof (tot_inf _ _ _ _ _ _ _ SRY) as TOTC.
      replace (SP + AddrPS.o_z_stream__total_out) with (SP + 40) in TOTC by lia.
       
      assert (FST4 : stk psegsS m4 SP (bv_unsigned sp)).
      { pose proof (ZcC2MainP.stk_of_wr_at_above m4 _ _ (SRWR _ _ _ _ _ _ _ SRY) ltac:(clear - SPB; lia) ltac:(clear; lia)) as SC.
        pose proof (stk_of_rw_cells psegsS m4 _ _ FRRY) as SD. cbn [cells_size csize] in SD.
        replace (SP + 112 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in SD by (clear - SPB; lia).
        replace (SP + 112) with (SP + 112) in SC by (clear; lia).
        exact (stk_merge psegsS m4 SP (SP + 112) (bv_unsigned sp) SC SD ltac:(clear - SPB; lia)). }
       
      assert (AIR : 0 <= u2_avail_in y < 2^32) by (clear - BY1 BY2 BY3 BY4 INL; zl; lia).
      assert (AOR : 0 <= u2_avail_out y < 2^32) by (clear - BY5 BY6 BY7 DL ZOY; zl; lia).
      assert (LENR : 0 <= u2_len y < 2^64) by (clear - BY1 BY2 BY3 BY4 INL; zl; lia).
      assert (LFR : 0 <= u2_left y < 2^64) by (clear - BY5 BY6 BY7 DL ZOY; zl; lia).
      assert (LNR : 0 <= u2_len y + u2_avail_in y < 2^64) by (clear - BY1 BY2 BY3 BY4 INL; zl; lia).
      assert (LAR : 0 <= u2_left y + u2_avail_out y < 2^64) by (clear - BY5 BY6 BY7 DL ZOY; zl; lia).
      assert (DVE : dlen - (u2_left y + u2_avail_out y) = zlength (ZcU2StepUS.u2_out y)) by (clear - BY7; zl; lia).
      assert (SLR : 0 <= zlength inb - (u2_len y + u2_avail_in y) < 2^64) by (clear - BY1 BY2 BY3 BY4 INL; zl; lia).
      to_evt.
      apply (ZcU2TopP.u2_exit _ m4 F4 fc4 ra4 gp tp q04 t14 t24 a14 a24 a34 a44 a54 a64 a74 (Z_to_bv 64 U2_MAX) s5 s6 s7 s8 s9 s10 s11
               t34 t44 t54 t64 SP dlc slc (u2_len y) (u2_left y) (u2_err y) (u2_avail_in y) (u2_avail_out y) (zlength inb) dlen
               MIY CAI4 CAO4 SLCY DLCY AIR AOR LENR LFR ltac:(clear - LI INL; lia) ltac:(clear - DL; lia) ERNG
               ltac:(clear - SPB; lia) ltac:(clear - SPB; lia) ltac:(unfold ZcC2MainP.hide in AP6; clear - AP6; lia)).
      intros m5 a15 a25 a35 s3n MI5 MU5 WM5 SLC5 DLC5 ES3N. apply evt_done. subst s3n.
      rewrite DVE in DLC5.
       
      {
        assert (W5OUT : ZcC2LoopP.wout [(slc, slc + 8); (dlc, dlc + 8)]).
        { unfold ZcC2LoopP.wout. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [exact SLCIMG| exact DLCIMG]. }
        assert (W5F : forall A n, SP <= A -> A + n <= bv_unsigned sp -> disjoint_from [(slc, slc + 8); (dlc, dlc + 8)] A n).
        { intros A n HA1 HA2. apply ZcC2LoopP.Forall_disjoint. unfold ZcC2MainP.hide in DLS, SLS.
          constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - HA1 HA2 DLS SLS SPB; lia. }
         
        assert (SR5 : ZiRepP.srep_inf_h ZRepP.HK_ZC m5 (bmap (d_blocks d2) LBL2) ZcU2LoopP.HA0 (SP) (u2_z y) (u2_s y)).
        { apply (ZiLawsHkP.curi_hkP ZRepP.HK_ZC m4 m5 _ _ _ _ _ ltac:(cbv; discriminate) SRY).
          - intros a Ha. apply MU5.
            destruct Ha as [[Hs _]|(b & blk & _ & Lb & Hr)].
            + unfold fp_strm in Hs.
              match type of Hs with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in Hs end.
              rewrite wa_unsigned by (clear - Hs SPB; lia). cbn [outside]. unfold ZcC2MainP.hide in DLS, SLS. clear - Hs DLS SLS SPB.
              split; [lia| split; [lia| exact I]].
            + pose proof (bmap_In _ _ _ _ Lb) as INNL.
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HPY (in_or_app _ _ _ (or_intror INNL))) as (B0 & _ & _ & B4 & _).
              pose proof (ZcC2MainP.rcr_apart_new st2 LB LBL2 m4 (bv_unsigned sp) dlc 8 blk HPY RDLC ltac:(clear - SPB AL; lia) INNL)
                as APD.
              pose proof (ZcC2MainP.rcr_apart_new st2 LB LBL2 m4 (bv_unsigned sp) slc 8 blk HPY RSLC ltac:(clear - SPB AL; lia) INNL)
                as APS.
              rewrite wa_unsigned by (clear - Hr B0 B4 AL SPB; lia). cbn [outside]. clear - Hr APD APS.
              split; [lia| split; [lia| exact I]].
          - exists (Z_to_bv 64 (src + u2_in_pos y)), (Z_to_bv 64 (u2_avail_in y)), (Z_to_bv 64 (dst + zlength (ZcU2StepUS.u2_out y))),
              (Z_to_bv 64 (u2_avail_out y)).
            unfold ZRepLawsP.zs_curwP.
            split; [eapply rw_cells_transport; [exact CNIY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]|].
            split; [eapply rw_cells_transport; [exact CAIY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]|].
            split; [eapply rw_cells_transport; [exact CNOY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]|].
            eapply rw_cells_transport; [exact CAOY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]. }
        assert (HP5 : RHEAP st2 (LB ++ LBL2) m5).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HPY| exact MU5| exact WM5|].
          constructor; [| constructor; [| constructor]].
          - exact (@ZcC2MainP.rcr_write_ok rc (LB ++ LBL2) (bv_unsigned sp) slc 8
                     (ZcC2MainP.rcr_weaken LB LBL2 _ _ slc 8 RSLC (Z.le_refl _)) ltac:(clear - SPB AL; lia)).
          - exact (@ZcC2MainP.rcr_write_ok rc (LB ++ LBL2) (bv_unsigned sp) dlc 8
                     (ZcC2MainP.rcr_weaken LB LBL2 _ _ dlc 8 RDLC (Z.le_refl _)) ltac:(clear - SPB AL; lia)). }
        assert (ERR5 : rw_cells psegsS m5 RERRNO [C4 errv2]).
        { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERRvY| exact MU5| exact WM5| exact W5OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
        assert (AUX5 : rauxv_ok m5 ab).
        { eapply rauxv_ok_frame; [exact AUXY| exact MU5| exact WM5|]. unfold RAUXV_CELL.
          constructor; [| constructor; [| constructor]]; cbn [fst snd];
            (split; [clear - SLCAB DLCAB SLC0 DLC0 SPB; lia|]); unfold ZcC2MainP.hide in SLI, DLI; [clear - SLI; lia| clear - DLI; lia]. }
        assert (AEF5 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 d2) by exact (ZcC2LoopP.aef_cells_frame_out m4 m5 _ d2 AEFY MU5 WM5 W5OUT).
        assert (ST5 : stk psegsS m5 lo SP) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.U2Kit.stk_wmono m4 m5 lo SP STY ltac:(clear - SPB; lia) WM5).
        assert (FST5 : stk psegsS m5 SP (bv_unsigned sp)) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.U2Kit.stk_wmono m4 m5 SP (bv_unsigned sp) FST4 ltac:(clear - SPB; lia) WM5).
        assert (SAV5 : rw_cells psegsS m5 (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rw_cells_transport; [exact FRRY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]. }
        pose proof (INFEND d2 st2 LB LBL2 m5 (Z_to_bv 64 (addr! (AddrPS.f_uncompress2_z + 0x13c))) (Z_to_bv 64 SP) gp tp q04 t14 t24
                      (Z_to_bv 64 (u2_err y)) (Z_to_bv 64 slc)
                      a15 a25 a35 a44 a54 a64 a74 (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (u2_len y + u2_avail_in y)) (Z_to_bv 64 (u2_left y))
                      s5 s6 s7 s8 s9 s10 s11 t34 t44 t54 t64 F4 fc4 lo ab errv2 ZcU2LoopP.HA0 (u2_s y) (u2_z y) (SP)) as H1E.
        rewrite !unsigned_lit in H1E by (clear - SPB; lia).
        specialize (H1E SR5 HP5 LRY (proj2 IDSY) ERR5 AUX5 MI5 ST5 ATL ltac:(unfold ZiEndWalkP.IE_STACK_P; clear - SPB; lia)
                        ltac:(clear - SPB; lia) AB SPM TP eq_refl FRMY ltac:(left; clear - SPB; lia)
                        ltac:(unfold ZiStmtDP.ZSTRM_SIZE'; clear - SPB; lia) ltac:(right; clear; lia)).
        

        assert (HNDE : ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0
                         (fun hk => Inflate.inflateEnd_m hk (u2_s y) (mkZCall [] 0 (u2_z y))) d2) = false).
        { unfold ZHooksSFacts.zlog.
          destruct (ZLogFacts.inflateEnd_log req_zc G0 (u2_s y) (mkZCall [] 0 (u2_z y))
                      (mkG (d_alloc_n d2) (d_sched32 d2) (d_cfg d2) [])) as [r0 Hr0].
          rewrite Hr0. destruct (inflateStateCheck (u2_s y)); [reflexivity|].
          cbn [zg_log]. unfold ZLogFacts.iend_frees. destruct (is_window_blk (u2_s y)); reflexivity. }
        apply (u2_rest_splitZ dlen (zlength inb) y d2 st2 _ QT _
                 (ZHooksSBrk.c_brk_keep_zliftZC raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
                    psegsS req_zc G0 _ d2 st2 _ _
                    (proj2 (ZHooksSFacts.zliftZC_implM_nodeny raw_malloc raw_free psegsS _ req_zc G0
                              (fun hk => Inflate.inflateEnd_m hk (u2_s y) (mkZCall [] 0 (u2_z y))) d2 st2 _ _ HNDE) H1E) CBKY)).
        intros r3 d3 st3 ms3 [POSTE CBE]. cbv beta iota in POSTE.
        destruct POSTE as (t0E & t1E & t2E & a1E & a2E & a3E & a4E & a5E & a6E & a7E & t3E & t4E & t5E & t6E & FRE & fcE & m6
                           & -> & FRME & EZR & EDE & HP6 & SO6 & MI6 & ST6 & ERR6 & AUX6 & SC6 & PR6).
        ret_pc_lits.
         
        assert (PF : Permutation (ZiEndWalkP.ie_frees (u2_s y)) (map fst (d_blocks d2)))
          by exact (Permutation_trans (ie_frees_perm (u2_s y)) (Permutation_sym PBLY)).
        destruct (ZcC2MainP.rems_all _ _ _ LRY (proj2 IDSY) PF) as [LR0 BR0].
        rewrite LR0, app_nil_r in HP6, PR6. rewrite BR0 in EDE.
         
        assert (XST : forall a, ~ (SP + AddrPS.o_z_stream__state <= a < SP + AddrPS.o_z_stream__state + 8) <->
                                ~ (SP + 56 <= a < SP + 64)) by (intros a; split; intros N X; apply N; clear - X; lia).
        assert (SAV6 : rw_cells psegsS m6 (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rpres_rw_cells; [exact PR6| exact SAV5| left; clear - SPB; lia|]. cbn [cells_size csize].
          intros a Ha. apply XST. clear - Ha; lia. }
        assert (FST6 : stk psegsS m6 SP (bv_unsigned sp)).
        { pose proof (stk_split psegsS m5 SP (SP + 56) (bv_unsigned sp) FST5 ltac:(clear - SPB; lia)) as [F1 F23].
          pose proof (stk_split psegsS m5 (SP + 56) (SP + 64) (bv_unsigned sp) F23 ltac:(clear - SPB; lia)) as [_ F3].
          pose proof (stk_rpres _ _ _ m5 m6 _ _ PR6 F1 ltac:(clear; lia) ltac:(intros a Ha; apply XST; clear - Ha; lia)) as G1.
          pose proof (stk_rpres _ _ _ m5 m6 _ _ PR6 F3 ltac:(clear; lia) ltac:(intros a Ha; apply XST; clear - Ha; lia)) as G3.
          pose proof (stk_of_rw_cells psegsS m6 _ _ SC6) as G2. cbn [cells_size csize] in G2.
          replace (SP + AddrPS.o_z_stream__state) with (SP + 56) in G2 by (clear; lia).
          replace (SP + 56 + Z.of_nat (8 + 0)) with (SP + 64) in G2 by (clear; lia).
          exact (stk_merge psegsS m6 SP (SP + 64) (bv_unsigned sp) (stk_merge psegsS m6 SP (SP + 56) (SP + 64) G1 G2 ltac:(clear; lia)) G3
                   ltac:(clear - SPB; lia)). }
         
        apply (ZcU2TopP.u2_rc _ m6 FRE fcE _ gp tp t0E t1E t2E (Z_to_bv 64 slc) _ a1E a2E a3E a4E a5E a6E a7E (Z_to_bv 64 U2_MAX)
                 (Z_to_bv 64 (u2_left y)) s5 s6 s7 s8 s9 s10 s11 t3E t4E t5E t6E ra s0 s1 s2 s3 s4 SP (u2_err y)
                 (u2_len y + u2_avail_in y) SAV6 ltac:(clear - SPB; lia) ltac:(clear - SPB; lia) ERNG LNR).
        intros a1F. apply evt_done.
         
        assert (URES : ZcU2TopModelUS.u2_res dlen (zlength inb) y =
                       ((if u2_err y =? Z_STREAM_END then Z_OK
                         else if u2_err y =? Z_NEED_DICT then Z_DATA_ERROR
                         else if (u2_err y =? Z_BUF_ERROR) && (u2_len y + u2_avail_in y =? 0) then Z_DATA_ERROR
                         else u2_err y),
                        ZcU2StepUS.u2_out y, zlength (ZcU2StepUS.u2_out y), zlength inb - (u2_len y + u2_avail_in y))).
        { unfold ZcU2TopModelUS.u2_res. cbv zeta.
          rewrite (ZIface.wrap64_id (u2_len y + u2_avail_in y) LNR), (ZIface.wrap64_id (u2_left y + u2_avail_out y) LAR).
          rewrite DVE.
          rewrite (ZIface.wrap64_id (zlength (ZcU2StepUS.u2_out y))) by (clear - ZOY BY5 BY6 BY7 DL; zl; lia).
          rewrite (ZIface.wrap64_id (zlength inb - (u2_len y + u2_avail_in y)) SLR).
          reflexivity. }
        rewrite URES. unfold QT. cbv beta iota. unfold ZcStmtDP.zc_postu. cbn [fst snd].
        rewrite HSP, Z_to_bv_bv_unsigned.
        assert (RTOT : rpres LB (bv_unsigned sp) (ZcStmtDP.zcX dst dlen dlc slc) m m6).
        { eapply rpres_trans; [exact PRY|]. eapply rpres_trans.
          - apply (ZcC2MainP.rpres_of_munch_gen _ _ _ m4 m5 _ MU5 WM5). intros a Ha HC NX. cbn [outside].
            split; [intros Hin; apply NX; unfold ZcStmtDP.zcX; right; right; left; split; [clear - SLC0; lia| exact Hin]|].
            split; [intros Hin; apply NX; unfold ZcStmtDP.zcX; right; left; exact Hin| exact I].
          - eapply ZcC2MainP.rpres_restrict.
            + eapply rpres_weaken; [exact PR6| clear - SPB; lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
            + intros a Ha HC Xa. cbv beta in Xa. exfalso.
              exact (ZcC2MainP.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(clear - Xa SPB; lia) HC). }
        assert (DLC6 : rw_cells psegsS m6 dlc [C8 (Z_to_bv 64 (zlength (ZcU2StepUS.u2_out y)))]).
        { eapply rpres_rw_cells; [exact PR6| exact DLC5| apply (ZcC2MainP.rcr_lower _ _ _ _ _ RDLC); clear - SPB; lia|].
          cbn [cells_size csize]. intros a Ha. apply XST. unfold ZcC2MainP.hide in DLS. clear - Ha DLS SPB; lia. }
        assert (SLC6 : rw_cells psegsS m6 slc [C8 (Z_to_bv 64 (zlength inb - (u2_len y + u2_avail_in y)))]).
        { eapply rpres_rw_cells; [exact PR6| exact SLC5| apply (ZcC2MainP.rcr_lower _ _ _ _ _ RSLC); clear - SPB; lia|].
          cbn [cells_size csize]. intros a Ha. apply XST. unfold ZcC2MainP.hide in SLS. clear - Ha SLS SPB; lia. }
        assert (AEF6 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m6 d2).
        { eapply (ZcC2MainP.aef_cells_rpres _ _ _ m5 m6 d2 AEF5 PR6). intros a Ha. apply XST.
          unfold PAEF_EXT, PAEF_BLOCK in Ha. clear - Ha SPB; lia. }
        assert (RCR : -2^31 <= (if u2_err y =? Z_STREAM_END then Z_OK
                                else if u2_err y =? Z_NEED_DICT then Z_DATA_ERROR
                                else if (u2_err y =? Z_BUF_ERROR) && (u2_len y + u2_avail_in y =? 0) then Z_DATA_ERROR
                                else u2_err y) < 2^31).
        { clear - ERNG. destruct (u2_err y =? Z_STREAM_END); cbv iota; [unfold Z_OK; lia|].
          destruct (u2_err y =? Z_NEED_DICT); cbv iota; [unfold Z_DATA_ERROR; lia|].
          destruct (_ && _); cbv iota; [unfold Z_DATA_ERROR; lia| exact ERNG]. }
         
          assert (OUT4 : rw_cells psegsS m4 dst ([CB (length (ZcU2StepUS.u2_out y)) (to_bytes (ZcU2StepUS.u2_out y))]
                                                 ++ [CB (Z.to_nat (dlen - zlength (ZcU2StepUS.u2_out y))) junkY])).
          { apply (proj2 (Malloc_ifaceP.rw_cells_app psegsS m4 dst _ _)). cbn [cells_size csize]. rewrite Nat.add_0_r.
            split; [exact OPREY|]. exact ORY. }
          assert (CS : Z.of_nat (cells_size ([CB (length (ZcU2StepUS.u2_out y)) (to_bytes (ZcU2StepUS.u2_out y))]
                                              ++ [CB (Z.to_nat (dlen - zlength (ZcU2StepUS.u2_out y))) junkY])) = dlen).
          { cbn [cells_size csize app]. rewrite Nat.add_0_r. clear - BY5 BY6 BY7 ZOY. zl. lia. }
          assert (OUT6 : rw_cells psegsS m6 dst ([CB (length (ZcU2StepUS.u2_out y)) (to_bytes (ZcU2StepUS.u2_out y))]
                                                 ++ [CB (Z.to_nat (dlen - zlength (ZcU2StepUS.u2_out y))) junkY])).
          { eapply rpres_rw_cells; [exact PR6| |rewrite CS; apply (ZcC2MainP.rcr_lower _ _ _ _ _ RDST); clear - SPB; lia|].
            - eapply rw_cells_transport; [exact OUT4| exact MU5| exact WM5|]. apply ZcC2LoopP.Forall_disjoint. rewrite CS.
              unfold ZcC2MainP.hide in AP2, AP4.
              constructor; [| constructor; [| constructor]]; cbn [fst snd]; [clear - AP4; lia| clear - AP2; lia].
            - rewrite CS. intros a Ha. apply XST. unfold ZcC2MainP.hide in DS'. clear - Ha DS' SPB; lia. }
          exists t0E, t1E, t2E, a1F, a2E, a3E, a4E, a5E, a6E, a7E, t3E, t4E, t5E, t6E, FRE, fcE, m6, junkY.
          split; [reflexivity|]. split; [exact FRME|]. split; [exact HP6|]. split; [exact CBE|]. split; [rewrite SO6; exact SOY|].
           
          split; [rewrite EDE; exact (fin_rel d d2 _ _ DFRY DTEY)|].
          split; [rewrite EDE; exact EORY|].
          split; [rewrite EDE, ZcC2MainP.sdb_alloc, ZcC2MainP.sda_alloc; unfold ZcStmtDP.ZC_TICKS; clear - TKY; lia|].
          split.
          { apply (ZcC2MainP.aef_cells_eqd m6 d2); [exact AEF6| | |]; rewrite EDE; destruct d2; reflexivity. }
          split; [exact MI6|]. split; [exact (stk_merge psegsS m6 lo SP (bv_unsigned sp) ST6 FST6 ltac:(clear - SPB; lia))|].
          split; [rewrite EQEY in ERR6; rewrite EDE; exact ERR6|]. split; [exact AUX6|].
          split; [clear - BY5 BY6 BY7 ZOY; zl; lia|]. split; [exact BY10|].
          split; [exact OUT6|].
          split; [exact DLC6|].
          split; [intros _; exact SLC6|].
          split; [exact RTOT|]. split; [exact RCR|].
          split; [intros _; reflexivity|].
          split; [clear - BY5 BY6 BY7 ZOY; zl; lia|].
          exact SLR. }
  Qed.

  

  Ltac lw1 H := let X := fresh "UH" in unhide H X; LiaFastL.alia.
  Ltac lw2 H1 H2 := let X := fresh "UH" in let Y := fresh "UH" in unhide H1 X; unhide H2 Y; LiaFastL.alia.
  Ltac lw3 H1 H2 H3 :=
    let X := fresh "UH" in let Y := fresh "UH" in let Z := fresh "UH" in unhide H1 X; unhide H2 Y; unhide H3 Z; LiaFastL.alia.

  

  Definition inner_link :
    Contracts.Uncompress.Link.binding (Contracts.Uncompress.Plain.effects_at Width.SizeT) (Contracts.Uncompress.Plain.image_at Width.SizeT).
  Proof.
    refine (Binding.bind (Contracts.Uncompress.Plain.realize_at Width.SizeT) (Contracts.Uncompress.Plain.from_machine Width.SizeT _)).
    intros s Pre. destruct s as [mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv].
    cbn [Contracts.Uncompress.Plain.native_pre_at] in Pre.
    destruct Pre as (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H32 & H33 & H34 & H36 & H37 & H38 & H42 & H43 & H44 & H45 & H47 & H48 & H49 & H51 & Extra).
    destruct slc as [slc|]; [|contradiction].
    destruct Extra as (H29 & H30 & H31 & H35 & H39 & H40 & H41 & H46 & H50).
    exact (uncompress2z_proof d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51).
  Defined.

  Lemma inner_call : uncompress2z_stmtP.
  Proof.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv. intros.
    refine (Contracts.Uncompress.Plain.lower_at Width.SizeT (Binding.callbacks inner_link)
      (Contracts.Uncompress.Plain.mk_call Binding.witness
        d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 FR fc lo ab dst dlc src (Some slc) dlen inb junk errv) _).
    cbn [Contracts.Uncompress.Plain.native_pre_at]. Binding.discharge.
  Qed.

  Theorem uncompress2_proof : ZcStmtDP.uncompress2_stmtP.
  Proof using DINF STUCK CARI UIINF TOTI U2DT CARINIT UIINIT SRWR INFINIT INFEND.    
    unfold ZcStmtDP.uncompress2_stmtP, ZcStmtDP.P_UNCOMPRESS2.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src slc dlen inb junk errv
           HP AEF ERR EQE CBRK AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 SLC SLC8 SLC0 RSRC RDST RDLC RSLC AP1 AP2 AP3 AP4 AP5 AP6
           UR DSTIMG PAD DLCIMG SLCIMG SRCIMG DSTAB DLCAB SLCAB SRCAB.
    pose proof (@ATOP_lo rc) as AL. unfold ZcStmtDP.ZC_STACK_P in LOSP.
    hideH AP1. hideH AP2. hideH AP3. hideH AP4. hideH AP5. hideH AP6. hideH DSTIMG. hideH DLCIMG. hideH SLCIMG. hideH SRCIMG.
    assert (LI : 0 <= zlength inb) by apply zlength_nonneg.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(lia)) as (DSEP & DLC0). hideH DSEP.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo slc 8 HP RSLC ltac:(lia) ATL ltac:(lia)) as (SSEP & _). hideH SSEP.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo (src - 4) (zlength inb + 4) HP RSRC ltac:(lia) ATL ltac:(lia)) as (RSEP & _). hideH RSEP.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo dst dlen HP RDST ltac:(lia) ATL ltac:(lia)) as (TSEP & _). hideH TSEP.
     
    to_evt.
    apply (ZcU2TopP.u2w_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc slc dlen (zlength inb) MI ST ltac:(lia) SP16 ltac:(lia)
             DLC DLC0 DLC8 ltac:(lia) DSEP SLC SLC0 SLC8 ltac:(lia) SSEP).
    intros m1 j0 MI1 ST1 FR1 DLC1 SLC1 MU1 WM1. apply evt_done.
     
    assert (W1OUT : ZcC2LoopP.wout [(bv_unsigned sp + -48, bv_unsigned sp)]).
    { unfold ZcC2LoopP.wout. constructor; [| constructor]. cbn [fst snd]. right. lia. }
    assert (HP1 : RHEAP st LB m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [| constructor]. left. cbn [fst]. lia. }
    assert (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m1 d) by exact (ZcC2LoopP.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT).
    assert (UR1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m1) by exact (ZcC2LoopP.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegsS m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL.
      constructor; [| constructor]. cbn [fst snd]. split; [lia|]. right; lia. }
    assert (INB1 : bytes_at psegsS m1 src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map.
      apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. unfold zlength in *. lw1 RSEP. }
    assert (PAD1 : bytes_at psegsS m1 (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [exact PAD| exact MU1|]. cbn [to_bytes map length]. change (Z.of_nat 4) with 4.
      apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. lw1 RSEP. }
    assert (DST1 : rw_cells psegsS m1 dst [CB (Z.to_nat dlen) junk]).
    { eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopP.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor]. cbn [fst snd]. lw1 TSEP. }
     
    pose proof FR1 as FRS.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m1 _ [CB 8 j0]
                    [C8 (Z_to_bv 64 (zlength inb)); C8 (Z_to_bv 64 dlen); C8 s1; C8 s0; C8 ra])) in FRS.
    destruct FRS as [FJ1 FRS].
    match type of FRS with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -40) in FRS by (cbn; lia) end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m1 _ [C8 (Z_to_bv 64 (zlength inb))] [C8 (Z_to_bv 64 dlen); C8 s1; C8 s0; C8 ra])) in FRS.
    destruct FRS as [FL1 FRS].
    match type of FRS with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -32) in FRS by (cbn; lia) end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m1 _ [C8 (Z_to_bv 64 dlen)] [C8 s1; C8 s0; C8 ra])) in FRS.
    destruct FRS as [FD1 FS1].
    match type of FS1 with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) in FS1 by (cbn; lia) end.
     
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    pose proof (inner_call d st LB m1 (Z_to_bv 64 (addr! (AddrPS.f_uncompress2 + 0x34))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp
                  t0 t1 t2 (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  lo ab dst (bv_unsigned sp + -32) src (bv_unsigned sp + -40) dlen inb junk errv) as INNER.
    rewrite !USP in INNER.
    eapply ZcC2MainP.implM_post_evt.
    -  
      apply INNER; clear INNER;
        try first [ exact HP1 | exact AEF1 | exact ERR1 | exact EQE | exact CBRK | exact AUX1 | exact MI1 | exact ST1 | exact ATL | exact AB | exact TP | exact FRM
              | exact DS32 | exact DAN | exact DAT | exact DCF | exact INB1 | exact INBB | exact INL | exact SRC0 | exact DST1
              | exact DL | exact DST0 | exact FD1 | exact FL1 | exact AP1 | exact UR1 | exact DSTIMG | exact SRCIMG | exact PAD1
              | exact DSTAB | exact SRCAB ].
      all: try first [ (apply (ZcC2MainP.rcr_lower _ _ _ _ _ RSRC); LiaFastL.alia) | (apply (ZcC2MainP.rcr_lower _ _ _ _ _ RDST); LiaFastL.alia)
                     | (lazymatch goal with |- _ mod 2 = 0 => vm_compute; reflexivity end) ].
      all: try (lazymatch goal with |- _ \/ _ =>
                  first [ (lw1 TSEP) | (lw1 RSEP) | (left; LiaFastL.alia) | (right; LiaFastL.alia) ] end).
      all: try LiaFastL.alia.
      all: first [ (unfold ZcStmtDP.ZC_STACK_P; LiaFastL.alia) | (lw1 TSEP) | (lw1 RSEP)
                 | (left; LiaFastL.alia) | (right; LiaFastL.alia) ].
    - intros [[[[rcv out] dlen'] slen'] d'] st' ms' POST. cbv beta iota in POST. unfold ZcStmtDP.zc_postu in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & junk'
                        & -> & FRM' & HP2 & CB2 & SO2 & ED2 & EOR2 & TK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & OL2 & OB2 & OUT2 & DLC2 & SLC2 & PR2
                        & RCR & DLE & DLR2 & SLR2).
      hideH EOR2.    
      specialize (SLC2 ltac:(lia)).
      ret_pc_lits. rewrite ?USP in ST2. rewrite ?USP in PR2.
       
      assert (FJ2 : rw_cells psegsS m2 (bv_unsigned sp + -48) [CB 8 j0]).
      { eapply rpres_rw_cells; [exact PR2| exact FJ1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FS2 : rw_cells psegsS m2 (bv_unsigned sp + -24) [C8 s1; C8 s0; C8 ra]).
      { eapply rpres_rw_cells; [exact PR2| exact FS1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -48)
                      [CB 8 j0; C8 (Z_to_bv 64 slen'); C8 (Z_to_bv 64 dlen'); C8 s1; C8 s0; C8 ra]).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegsS m2 _ [CB 8 j0]
                        [C8 (Z_to_bv 64 slen'); C8 (Z_to_bv 64 dlen'); C8 s1; C8 s0; C8 ra])). split; [exact FJ2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -40) by (cbn; lia) end.
        apply (proj2 (Malloc_ifaceP.rw_cells_app psegsS m2 _ [C8 (Z_to_bv 64 slen')] [C8 (Z_to_bv 64 dlen'); C8 s1; C8 s0; C8 ra])).
        split; [exact SLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -32) by (cbn; lia) end.
        apply (proj2 (Malloc_ifaceP.rw_cells_app psegsS m2 _ [C8 (Z_to_bv 64 dlen')] [C8 s1; C8 s0; C8 ra])). split; [exact DLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) by (cbn; lia) end. exact FS2. }
      assert (DLO2 : rw_cells psegsS m2 dlc [C8 (Z_to_bv 64 dlen)]).
      { eapply rpres_rw_cells; [exact PR2| exact DLC1| apply (ZcC2MainP.rcr_lower _ _ _ _ _ RDLC); lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw3 AP2 DSEP DLCIMG. }
      assert (SLO2 : rw_cells psegsS m2 slc [C8 (Z_to_bv 64 (zlength inb))]).
      { eapply rpres_rw_cells; [exact PR2| exact SLC1| apply (ZcC2MainP.rcr_lower _ _ _ _ _ RSLC); lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw3 AP4 SSEP SLCIMG. }
       
      apply (ZcU2TopP.u2w_epi _ m2 FR' fc' _ gp tp t0' t1' t2' _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' ra s0 s1 (Z_to_bv 64 dlen) (Z_to_bv 64 (zlength inb)) (bv_unsigned sp + -48) dlc slc dlen' slen' j0
               MI2 FR2 DLO2 SLO2 ltac:(LiaFastL.alia) ltac:(LiaFastL.alia) DLC0 ltac:(LiaFastL.alia) SLC0 ltac:(LiaFastL.alia) ltac:(lw1 DSEP) ltac:(lw1 SSEP) ltac:(lw1 AP6)).
      intros m3 a1'' a2'' MI3 MU3 WM3 DLC3 SLC3. apply evt_done.
       
      unfold ZcStmtDP.zc_postu.
      replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned.
      assert (W3OUT : ZcC2LoopP.wout [(slc, slc + 8); (dlc, dlc + 8)]).
      { unfold ZcC2LoopP.wout. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [exact SLCIMG| exact DLCIMG]. }
      exists t0', t1', t2', a1'', a2'', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, junk'.
      split; [reflexivity|]. split; [exact FRM'|].
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. constructor; [| constructor; [| constructor]].
        - exact (@ZcC2MainP.rcr_write_ok rc LB (bv_unsigned sp) slc 8 RSLC ltac:(lia)).
        - exact (@ZcC2MainP.rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(lia)). }
      split; [exact CB2|]. split; [exact SO2|]. split; [exact ED2|]. split; [exact EOR2|]. split; [exact TK2|].
      split; [exact (ZcC2LoopP.aef_cells_frame_out m2 m3 _ d' AEF2 MU3 WM3 W3OUT)|].
      split; [exact MI3|].
      split.
      { pose proof (stk_of_rw_cells psegsS m2 _ _ FR2) as SB.
        match type of SB with stk _ _ _ ?B => replace B with (bv_unsigned sp) in SB by (cbn; lia) end.
        pose proof (stk_merge psegsS m2 lo (bv_unsigned sp + -48) (bv_unsigned sp) ST2 SB ltac:(lia)) as ST2'.
        eapply stk_transport_disjoint; [exact ST2'| exact MU3| exact WM3|].
        apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [lw1 SSEP| lw1 DSEP]. }
      split.
      { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
      split.
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
        constructor; [| constructor; [| constructor]]; cbn [fst snd]; (split; [LiaFastL.alia|]); [lw1 SLCIMG| lw1 DLCIMG]. }
      split; [exact OL2|]. split; [exact OB2|].
      split.
      { eapply rw_cells_transport; [exact OUT2| exact MU3| exact WM3|]. apply ZcC2LoopP.Forall_disjoint.
        constructor; [| constructor; [| constructor]]; cbn [fst snd cells_size csize]; unfold zlength in *; [lw1 AP4| lw1 AP2]. }
      split; [exact DLC3|].
      split; [intros _; exact SLC3|].
      split.
      { eapply rpres_trans; [| eapply rpres_trans].
        -  
          apply (ZcC2MainP.rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. exact (ZcC2MainP.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(LiaFastL.alia) HC).
        -  
          eapply ZcC2MainP.rpres_restrict.
          + eapply rpres_weaken; [exact PR2| lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
          + intros a Ha HC Xa. unfold ZcStmtDP.zcX in Xa |- *.
            destruct Xa as [Xa|[Xa|[[_ Xa]|Xa]]]; [left; exact Xa| | | right; right; right; exact Xa];
              exfalso; exact (ZcC2MainP.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(LiaFastL.alia) HC).
        -  
          apply (ZcC2MainP.rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. cbn [outside].
          split; [intros Hin; apply NX; unfold ZcStmtDP.zcX; right; right; left; split; [lia| exact Hin]|].
          split; [intros Hin; apply NX; unfold ZcStmtDP.zcX; right; left; exact Hin| exact I]. }
      split; [exact RCR|]. split; [exact DLE|]. split; [exact DLR2|]. exact SLR2.
  Qed.

  

  Theorem uncompress_proof : ZcStmtDP.uncompress_stmtP.
  Proof using DINF STUCK CARI UIINF TOTI U2DT CARINIT UIINIT SRWR INFINIT INFEND.    
    unfold ZcStmtDP.uncompress_stmtP, ZcStmtDP.P_UNCOMPRESS.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src dlen inb junk errv
           HP AEF ERR EQE CBRK AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 RSRC RDST RDLC AP1 AP2 AP3
           UR DSTIMG PAD DLCIMG SRCIMG DSTAB DLCAB SRCAB.
    pose proof (@ATOP_lo rc) as AL. unfold ZcStmtDP.ZC_STACK_P in LOSP.
    hideH AP1. hideH AP2. hideH AP3. hideH DSTIMG. hideH DLCIMG. hideH SRCIMG.
    assert (LI : 0 <= zlength inb) by apply zlength_nonneg.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(lia)) as (DSEP & DLC0). hideH DSEP.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo (src - 4) (zlength inb + 4) HP RSRC ltac:(lia) ATL ltac:(lia)) as (RSEP & _). hideH RSEP.
    destruct (ZcC2MainP.rcr_side st LB m (bv_unsigned sp) lo dst dlen HP RDST ltac:(lia) ATL ltac:(lia)) as (TSEP & _). hideH TSEP.
     
    to_evt.
    apply (ZcU2TopP.uw_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen (zlength inb) MI ST ltac:(lia) SP16 ltac:(lia)
             DLC DLC0 DLC8 ltac:(lia) DSEP).
    intros m1 MI1 ST1 FR1 DLC1 MU1 WM1. apply evt_done.
     
    assert (W1OUT : ZcC2LoopP.wout [(bv_unsigned sp + -32, bv_unsigned sp)]).
    { unfold ZcC2LoopP.wout. constructor; [| constructor]. cbn [fst snd]. right. lia. }
    assert (HP1 : RHEAP st LB m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [| constructor]. left. cbn [fst]. lia. }
    assert (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m1 d) by exact (ZcC2LoopP.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT).
    assert (UR1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m1) by exact (ZcC2LoopP.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegsS m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL.
      constructor; [| constructor]. cbn [fst snd]. split; [lia|]. right; lia. }
    assert (INB1 : bytes_at psegsS m1 src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map.
      apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. unfold zlength in *. lw1 RSEP. }
    assert (PAD1 : bytes_at psegsS m1 (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [exact PAD| exact MU1|]. cbn [to_bytes map length]. change (Z.of_nat 4) with 4.
      apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. lw1 RSEP. }
    assert (DST1 : rw_cells psegsS m1 dst [CB (Z.to_nat dlen) junk]).
    { eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopP.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor]. cbn [fst snd]. lw1 TSEP. }
     
    pose proof FR1 as FRS.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m1 _ [C8 (Z_to_bv 64 (zlength inb))] [C8 (Z_to_bv 64 dlen); C8 s0; C8 ra])) in FRS.
    destruct FRS as [FL1 FRS].
    match type of FRS with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) in FRS by (cbn; lia) end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsS m1 _ [C8 (Z_to_bv 64 dlen)] [C8 s0; C8 ra])) in FRS.
    destruct FRS as [FD1 FS1].
    match type of FS1 with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -16) in FS1 by (cbn; lia) end.
     
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof (inner_call d st LB m1 (Z_to_bv 64 (addr! (AddrPS.f_uncompress + 0x28))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp
                  t0 t1 t2 (Z_to_bv 64 dlc) s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  lo ab dst (bv_unsigned sp + -24) src (bv_unsigned sp + -32) dlen inb junk errv) as INNER.
    rewrite !USP in INNER.
    eapply ZcC2MainP.implM_post_evt.
    -  
      apply INNER; clear INNER;
        try first [ exact HP1 | exact AEF1 | exact ERR1 | exact EQE | exact CBRK | exact AUX1 | exact MI1 | exact ST1 | exact ATL | exact AB | exact TP | exact FRM
              | exact DS32 | exact DAN | exact DAT | exact DCF | exact INB1 | exact INBB | exact INL | exact SRC0 | exact DST1
              | exact DL | exact DST0 | exact FD1 | exact FL1 | exact AP1 | exact UR1 | exact DSTIMG | exact SRCIMG | exact PAD1
              | exact DSTAB | exact SRCAB ].
      all: try first [ (apply (ZcC2MainP.rcr_lower _ _ _ _ _ RSRC); LiaFastL.alia) | (apply (ZcC2MainP.rcr_lower _ _ _ _ _ RDST); LiaFastL.alia)
                     | (lazymatch goal with |- _ mod 2 = 0 => vm_compute; reflexivity end) ].
      all: try (lazymatch goal with |- _ \/ _ =>
                  first [ (lw1 TSEP) | (lw1 RSEP) | (left; LiaFastL.alia) | (right; LiaFastL.alia) ] end).
      all: try LiaFastL.alia.
      all: first [ (unfold ZcStmtDP.ZC_STACK_P; LiaFastL.alia) | (lw1 TSEP) | (lw1 RSEP)
                 | (left; LiaFastL.alia) | (right; LiaFastL.alia) ].
    - intros [[[[rcv out] dlen'] slen'] d'] st' ms' POST. cbv beta iota in POST. unfold ZcStmtDP.zc_postu in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & junk'
                        & -> & FRM' & HP2 & CB2 & SO2 & ED2 & EOR2 & TK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & OL2 & OB2 & OUT2 & DLC2 & SLC2 & PR2
                        & RCR & DLE & DLR2 & SLR2).
      hideH EOR2.    
      specialize (SLC2 ltac:(lia)).
      ret_pc_lits. rewrite ?USP in ST2. rewrite ?USP in PR2.
       
      assert (FS2 : rw_cells psegsS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
      { eapply rpres_rw_cells; [exact PR2| exact FS1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -32) [C8 (Z_to_bv 64 slen'); C8 (Z_to_bv 64 dlen'); C8 s0; C8 ra]).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegsS m2 _ [C8 (Z_to_bv 64 slen')] [C8 (Z_to_bv 64 dlen'); C8 s0; C8 ra])).
        split; [exact SLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) by (cbn; lia) end.
        apply (proj2 (Malloc_ifaceP.rw_cells_app psegsS m2 _ [C8 (Z_to_bv 64 dlen')] [C8 s0; C8 ra])). split; [exact DLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -16) by (cbn; lia) end. exact FS2. }
      assert (DLO2 : rw_cells psegsS m2 dlc [C8 (Z_to_bv 64 dlen)]).
      { eapply rpres_rw_cells; [exact PR2| exact DLC1| apply (ZcC2MainP.rcr_lower _ _ _ _ _ RDLC); lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw3 AP2 DSEP DLCIMG. }
       
      apply (ZcU2TopP.uw_epi _ m2 FR' fc' _ gp tp t0' t1' t2' s1 _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' ra s0 (Z_to_bv 64 dlen) (Z_to_bv 64 slen') (bv_unsigned sp + -32) dlc dlen'
               MI2 FR2 DLO2 ltac:(LiaFastL.alia) ltac:(LiaFastL.alia) DLC0 ltac:(LiaFastL.alia) ltac:(lw1 DSEP)).
      intros m3 a1'' MI3 MU3 WM3 DLC3. apply evt_done.
       
      unfold ZcStmtDP.zc_postu.
      replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned.
      assert (W3OUT : ZcC2LoopP.wout [(dlc, dlc + 8)]).
      { unfold ZcC2LoopP.wout. constructor; [| constructor]. cbn [fst snd]. exact DLCIMG. }
      exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, junk'.
      split; [reflexivity|]. split; [exact FRM'|].
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. constructor; [| constructor].
        exact (@ZcC2MainP.rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(lia)). }
      split; [exact CB2|]. split; [exact SO2|]. split; [exact ED2|]. split; [exact EOR2|]. split; [exact TK2|].
      split; [exact (ZcC2LoopP.aef_cells_frame_out m2 m3 _ d' AEF2 MU3 WM3 W3OUT)|].
      split; [exact MI3|].
      split.
      { pose proof (stk_of_rw_cells psegsS m2 _ _ FR2) as SB.
        match type of SB with stk _ _ _ ?B => replace B with (bv_unsigned sp) in SB by (cbn; lia) end.
        pose proof (stk_merge psegsS m2 lo (bv_unsigned sp + -32) (bv_unsigned sp) ST2 SB ltac:(lia)) as ST2'.
        eapply stk_transport_disjoint; [exact ST2'| exact MU3| exact WM3|].
        apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. lw1 DSEP. }
      split.
      { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
      split.
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
        constructor; [| constructor]. cbn [fst snd]. split; [lia|]. lw1 DLCIMG. }
      split; [exact OL2|]. split; [exact OB2|].
      split.
      { eapply rw_cells_transport; [exact OUT2| exact MU3| exact WM3|]. apply ZcC2LoopP.Forall_disjoint.
        constructor; [| constructor]. cbn [fst snd cells_size csize]. unfold zlength in *. lw1 AP2. }
      split; [exact DLC3|].
      split; [intros C; exfalso; exact (C eq_refl)|].
      split.
      { eapply rpres_trans; [| eapply rpres_trans].
        -  
          apply (ZcC2MainP.rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. exact (ZcC2MainP.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(LiaFastL.alia) HC).
        -  
          eapply ZcC2MainP.rpres_restrict.
          + eapply rpres_weaken; [exact PR2| lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
          + intros a Ha HC Xa. unfold ZcStmtDP.zcX in Xa |- *.
            destruct Xa as [Xa|[Xa|[[_ Xa]|Xa]]]; [left; exact Xa| | | right; right; right; exact Xa];
              exfalso; exact (ZcC2MainP.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(LiaFastL.alia) HC).
        -  
          apply (ZcC2MainP.rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. apply NX. unfold ZcStmtDP.zcX. right; left. exact Hin. }
      split; [exact RCR|]. split; [exact DLE|]. split; [exact DLR2|]. exact SLR2.
  Qed.
End Main.
