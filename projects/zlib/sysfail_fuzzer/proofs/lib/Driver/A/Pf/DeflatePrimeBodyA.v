(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Api14 DeflateApi2 Deflate Trees DeflateLz.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A09_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_A09.                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation evtFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation evtF_doneA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
#[local] Abbreviation hset_findA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA.
#[local] Abbreviation vset_h := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_h.
#[local] Abbreviation vset_pc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc.
#[local] Abbreviation kset_nth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth.
#[local] Abbreviation rc_okZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ.
#[local] Abbreviation u8_pre := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre.
#[local] Abbreviation u8_val := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val.
#[local] Abbreviation u8_pc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc.
#[local] Abbreviation dpend14 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateApi2.deflatePending14_m.
#[local] Abbreviation dprime14 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflatePrime14_m.
#[local] Abbreviation dreset14 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m.
#[local] Abbreviation dblkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk.
#[local] Abbreviation dcheck := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgP" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Definition u8D09 (d : DS) : Z * DS :=
  if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
Definition ch09 (n : N) (d : DS) : N * DS :=
  ((if (n =? 0)%N then 0%N else (Z.to_N (fst (u8D09 d)) mod n)%N), snd (u8D09 d)).

Lemma mf_arm_frame09 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.
Lemma land_m257_range09 : forall a, 0 <= a < 2^64 -> 0 <= Z.land a (-257) < 2^64.
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 64) (-257)), Z.land_assoc, Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.
Lemma rc_okZ_range09 : forall r, 0 <= rc_okZ r <= 2.
Proof.
  intros r. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ.
  destruct (r =? Z_OK); [unfold DSL_OK| unfold DSL_LIBERR]; lia.
Qed.



Lemma pend_check14A9 : forall ds rc p b, DeflateApi2.deflatePending14_m ds = (rc, p, b) -> Deflate.deflateStateCheck ds = false ->
  p = 0 -> ds_pending ds = 0.
Proof.
  intros ds rc p b E C P0. unfold DeflateApi2.deflatePending14_m in E. rewrite C in E. cbv beta iota in E.
  lazymatch type of E with (if ?cnd then _ else _) = _ => destruct cnd end; injection E as _ E0 _;
    [rewrite <- E0 in P0; discriminate P0| rewrite E0; exact P0].
Qed.
Lemma tr_init_pendingA9 : forall s, ds_pending (Trees.tr_init s) = ds_pending s.
Proof.
  intros s. cbn [ds_pending Trees.tr_init Trees.init_block set_dyn_ltree_fc set_dyn_dtree_fc set_bl_tree_fc set_Freq set_opt_len
                 set_static_len set_sym_next set_matches set_bi_buf set_bi_valid]. reflexivity.
Qed.
Lemma clear_hash_pendingA9 : forall s, ds_pending (DeflateLz.clear_hash s) = ds_pending s.
Proof. intros s. unfold DeflateLz.clear_hash. cbn [ds_pending set_slid set_head]. reflexivity. Qed.
Lemma lm_init14_pendingA9 : forall s, ds_pending (Api14.lm_init14 s) = ds_pending s.
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c. destruct (DeflateLz.configuration_table (ds_level s)) as [[[g l] n] c].
  cbv beta iota zeta.
  generalize (clear_hash_pendingA9 (set_window_size s (2 * ds_w_size s))).
  generalize (DeflateLz.clear_hash (set_window_size s (2 * ds_w_size s))). intros ch Hc.
  cbn [ds_pending set_ins_h set_match_available set_match_length set_prev_length set_insert set_lookahead set_block_start
       set_strstart set_max_chain_length set_nice_match set_good_match set_max_lazy_match set_matches].
  rewrite Hc. reflexivity.
Qed.
Lemma rk_prefix_pendingA9 : forall s, ds_pending (Api14.rk_prefix s) = 0.
Proof. intros s. unfold Api14.rk_prefix. cbv zeta. destruct (_ <? 0); reflexivity. Qed.
Lemma resetkeep14_pendingA9 : forall s, Deflate.deflateStateCheck s = false -> ds_pending (fst (Api14.deflateResetKeep14 s)) = 0.
Proof.
  intros s C. unfold Api14.deflateResetKeep14. rewrite C. cbv zeta. cbn [fst].
  pose proof (rk_prefix_pendingA9 s) as RP. revert RP. generalize (Api14.rk_prefix s). intros R RP.
  pose proof (tr_init_pendingA9 (set_gzhead R 0)) as TP. revert TP. generalize (Trees.tr_init (set_gzhead R 0)). intros T TP.
  cbn [ds_pending set_match_available set_prev_length set_match_length set_lookahead set_block_start set_matches set_gzhead] in TP |- *.
  rewrite TP. exact RP.
Qed.
Lemma reset14_pending0A9 : forall ds zc dsr zr, Api14.deflateReset14_m ds zc = (dsr, zr) -> zr_rc zr = Z_OK -> ds_pending dsr = 0.
Proof.
  intros ds zc dsr zr E R. unfold Api14.deflateReset14_m, Api14.deflateReset14 in E.
  pose proof (resetkeep14_pendingA9 (set_strm ds (cstrm_of_call zc))) as KP.
  pose proof (Api14.deflateResetKeep14_ret (set_strm ds (cstrm_of_call zc))) as KR.
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s1 rcv]. cbn [fst snd] in KP, KR. cbv beta iota in E.
  destruct (Deflate.deflateStateCheck (set_strm ds (cstrm_of_call zc))); subst rcv.
  - change (Z_STREAM_ERROR =? Z_OK) with false in E. cbv beta iota in E. injection E as _ <-.
    unfold zret_of_cs in R. cbn [zr_rc] in R. unfold Z_OK, Z_STREAM_ERROR in R. discriminate R.
  - change (Z_OK =? Z_OK) with true in E. cbv beta iota in E. injection E as <- _.
    rewrite lm_init14_pendingA9. exact (KP eq_refl).
Qed.

Section Arm09SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
   
  Variable IN09 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> vmc -> list word -> word -> word -> word -> Prop.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.
  #[local] Abbreviation defh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh.

   
  Definition mWD09 : MDA (option defh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def dmA dfA psa_so set_so_psa.
   
  Definition mU16_09 : MDA Z :=
    ltac:(let t := eval cbv beta delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_prime] in
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_prime dmA dfA psa_so set_so_psa) in
          lazymatch t with bindD _ (fun _ => bindD _ (fun _ => bindD ?u _)) => exact u end).
  Definition hs09 (d : DS) (slot : N) (z : zstrm) (ds : deflate_state) (n : Z) : DS :=
    sd_h d (set_nthN slot (d_h d)
              {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := n |}).
  Definition line09 (bm u rcv pend pbits : Z) : list Z :=
    DslBytes.s "def_prime bits="%string ++ sdecZ bm ++ DslBytes.s " val="%string ++ sdecZ u
      ++ DslBytes.s " rc="%string ++ sdecZ rcv ++ DslBytes.s " pend="%string ++ udecZ pend
      ++ DslBytes.s " pbits="%string ++ sdecZ pbits ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl.
  Definition mNT09 (bm u rcv pend pbits : Z) : MDA unit := znote psa_so set_so_psa (line09 bm u rcv pend pbits).

   
  Definition ctx09 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition frame09 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 hw].
  Definition st09c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame09 F FB sv hw m /\ dfkA FB m.
  Definition st09 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st09c F FB RNG d s m c sv hw.
  Definition room09 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret09 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition src09 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hnv /\ (slot < 16)%N /\ 0 <= hnv < 2^64
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.
  Definition wres09 (w : option defh) (d : DS) (c : vmc) (pv : Z) (hw : word) : Prop :=
    match w with
    | None => pv = 0
    | Some (slot, hnv, z, ds) => src09 d c slot hnv z ds pv hw
    end.

   
  Definition wd_post09 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option defh) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret09 F FB (wz 2) SA9_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st09c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room09 d 21 d' /\ wres09 w d' c' pv hw.
  Definition u16_post09 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (hw : word)
      (w : option defh) (pv : Z) (s6 s7 s8 s9 s10 s11 : word)
      (u : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret09 F FB (wz 2) SA9_RET_U16 (wz u) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st09c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room09 d0 21 d' /\ wres09 w d' c' pv hw /\ 0 <= u < 2^16.
   
  Definition in_post09 (F : actxA) (FB : Z) (RNG : footprint) (d0 dx : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw p q rcw : word) (RET : Z) (s6 s7 s8 s9 s10 s11 : word) (a0 : word) (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem),
      ret09 F FB rcw RET a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ IN09 F FB RNG dx s m' c sv hw p q /\ room09 d0 21 dx.
  Definition nt_post09 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (c : vmc) (sv : list word)
      (hw p q rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret09 F FB rcw SA9_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ IN09 F FB RNG' d' s' m' c' sv hw p q
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room09 d0 22 d'.

   
  Hypothesis Z09S : zstepS 9%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_prime dmA dfA psa_so set_so_psa.

  Hypothesis STORE09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx09 F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      rw_cells psegsAS m (ac_s1 F + 112) [C8 w0]
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st09 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Hypothesis WD09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> st09 F FB RNG d s m sv (wz 0) -> room09 d 0 d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m /\ exit_kitA m -> frm0 fc ->
    implMDA RNG (mWD09 d) s
      (fun r s' RNG' ms' => wd_post09 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA9_RET_WD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_want_def) fc None m (seg_rom psegsAS)).

   
  Hypothesis RD09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    ctx09 F FB sv -> st09c F FB RNG d s m c sv hw -> 0 < zlength (d_prog d) ->
    exists P : list byte,
      VAT psegsAS m (V_A F) c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre (V_A F) c P
      /\ 0 < mv_prog_len c /\ shz0 psegsAS m (V_A F) VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c)
      /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
      /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
      /\ rng RNG (mv_prog c) (mv_prog_len c)
      /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))
      /\ fst (u8D09 d) = u8_val c P /\ 0 <= u8_val c P < 256
      /\ (forall (d0 : DS) (k : Z), room09 d0 k d -> room09 d0 k (snd (u8D09 d)))
      /\ (forall w pv, wres09 w d c pv hw -> wres09 w (snd (u8D09 d)) (vset_pc c (u8_pc c)) pv hw)
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (vset_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st09c F FB RNG (snd (u8D09 d)) s m' (vset_pc c (u8_pc c)) sv hw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.

   
  Hypothesis U16_09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (w : option defh) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> st09c F FB RNG d s m c sv hw -> room09 d0 21 d -> wres09 w d c pv hw -> frm0 fc ->
    implMDA RNG (mU16_09 d) s
      (fun r s' RNG' ms' => u16_post09 F FB RNG d0 m sv hw w pv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA9_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).

   
  Hypothesis SCOPE09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    ctx09 F FB sv -> st09c F FB RNG d s m c sv hw ->
    exists (b58 b60 : bv 8) (w1 w2 : word),
      0 <= FB /\ FB + 512 <= 2^64 /\ 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2^64
      /\ (shadow_of FB + 64 <= FB \/ FB + 512 <= shadow_of FB) /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (shadow_of FB + 58) [C1 b58] /\ rw_cells psegsAS m (FB + 464) [C4 w1]
      /\ rw_cells psegsAS m (shadow_of FB + 60) [C1 b60] /\ rw_cells psegsAS m (FB + 480) [C4 w2]
      /\ rng RNG (shadow_of FB + 58) 1 /\ rng RNG (FB + 464) 4 /\ rng RNG (shadow_of FB + 60) 1 /\ rng RNG (FB + 480) 4
      /\ forall m1 : mem,
           munch [(shadow_of FB + 58, shadow_of FB + 59); (FB + 464, FB + 468); (shadow_of FB + 60, shadow_of FB + 61);
                  (FB + 480, FB + 484)] m m1 ->
           wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (shadow_of FB + 58) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAS m1 (FB + 464) [C4 (wz 0)] ->
           rw_cells psegsAS m1 (shadow_of FB + 60) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAS m1 (FB + 480) [C4 (wz 0)] ->
           IN09 F FB RNG d s m1 c sv hw (wz 0) (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Hypothesis UNSCOPE09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word),
    ctx09 F FB sv -> IN09 F FB RNG d s m c sv hw p q ->
    exists b58 b60 : bv 8,
      0 <= shadow_of FB /\ shadow_of FB + 64 <= 2^64 /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (shadow_of FB + 58) [C1 b58] /\ rw_cells psegsAS m (shadow_of FB + 60) [C1 b60]
      /\ rng RNG (shadow_of FB + 58) 1 /\ rng RNG (shadow_of FB + 60) 1
      /\ forall m1 : mem,
           munch [(shadow_of FB + 58, shadow_of FB + 59); (shadow_of FB + 60, shadow_of FB + 61)] m m1 ->
           wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (shadow_of FB + 58) [C1 (Z_to_bv 8 (-8))] ->
           rw_cells psegsAS m1 (shadow_of FB + 60) [C1 (Z_to_bv 8 (-8))] ->
           st09c F FB RNG d s m1 c sv hw /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Hypothesis OPEN09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word),
    ctx09 F FB sv -> IN09 F FB RNG d s m c sv hw p q ->
    mem_inv psegsAS m /\ fpA F RNG /\ 0 <= FB /\ FB + 512 <= 2^64
    /\ rw_cells psegsAS m (FB + 464) [C4 p] /\ rw_cells psegsAS m (FB + 480) [C4 q]
    /\ rng RNG (FB + 464) 4 /\ rng RNG (FB + 480) 4
    /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 hw]
    /\ forall m1 : mem,
         munch [(FB + 464, FB + 468); (FB + 480, FB + 484)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
         rw_cells psegsAS m1 (FB + 464) [C4 (wz 0)] -> rw_cells psegsAS m1 (FB + 480) [C4 (wz 0)] ->
         IN09 F FB RNG d s m1 c sv hw (wz 0) (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

  

  Hypothesis PEND09a : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv prc pend pbits : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG d s m c sv hw p q -> src09 d c slot hnv z ds pv hw -> room09 d0 21 d -> frm0 fc ->
    dpend14 ds = (prc, pend, pbits) ->
    evtFA psegsAS RNG
      (fun ms' => 0 <= pend < 2^31 /\ 0 <= pbits < 2^31
                  /\ exists a0 : word,
                       in_post09 F FB RNG d0 (hs09 d slot z ds hnv) s m c sv hw (wz pend) (wz pbits) (wz 2) SA9_RET_PEND
                         s6 s7 s8 s9 s10 s11 a0 ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA9_RET_PEND) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 464))
             (wz (FB + 480)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS)).

   
  Hypothesis PEND09b : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (n : Z) (z : zstrm) (ds : deflate_state) (pv : Z) (rcw : word)
      (prc pend pbits : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG (hs09 d slot z ds n) s m c sv hw p q -> room09 d0 21 (hs09 d slot z ds n) ->
    nthN slot (pws c) 0 = pv -> (slot < 16)%N -> frm0 fc -> dpend14 ds = (prc, pend, pbits) ->
    evtFA psegsAS RNG
      (fun ms' => 0 <= pend < 2^31 /\ 0 <= pbits < 2^31
                  /\ exists a0 : word,
                       in_post09 F FB RNG d0 (hs09 d slot z ds n) s m c sv hw (wz pend) (wz pbits) rcw SA9_RET_PEND2
                         s6 s7 s8 s9 s10 s11 a0 ms')
      (MS (arm_regsSA F FB rcw (wz SA9_RET_PEND2) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 464))
             (wz (FB + 480)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS)).

   
  Hypothesis RESET09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (hnv : Z) (z : zstrm) (ds ds' : deflate_state) (zr : ZRet) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG (hs09 d slot z ds hnv) s m c sv hw p q -> room09 d0 21 (hs09 d slot z ds hnv) ->
    nthN slot (pws c) 0 = pv -> (slot < 16)%N -> frm0 fc ->
    dreset14 ds (mkZCall [] 0 z) = (ds', zr) ->
    evtFA psegsAS RNG
      (fun ms' => -2^31 <= zr_rc zr < 2^31
                  /\ (zr_rc zr = 0 -> ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE)
                  /\ in_post09 F FB RNG d0 (hs09 d slot (zr_strm zr) ds' hnv) s m c sv hw p q (wz 2) SA9_RET_RESET
                       s6 s7 s8 s9 s10 s11 (wz (zr_rc zr)) ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA9_RET_RESET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_deflateReset) fc None m (seg_rom psegsAS)).

  

  Hypothesis HSET09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z),
    ctx09 F FB sv -> IN09 F FB RNG (hs09 d slot z ds hnv) s m c sv hw p q -> room09 d0 21 (hs09 d slot z ds hnv) ->
    nthN slot (pws c) 0 = pv -> 0 < pv -> (slot < 16)%N -> 0 <= hnv < 2^64 ->
    exists islot : Z,
      VAT psegsAS m (V_A F) c /\ vmc_wf c /\ shz0 psegsAS m (V_A F) VSIZE
      /\ 0 <= V_A F /\ V_A F + 648 <= 2^47
      /\ hset_findA (mv_h c) 0 16 pv = Some islot
      /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
          forall (n0 : Z) (m1 : mem),
           nth_error (mv_h c) (Z.to_nat islot) = Some (3, pv, n0) ->
           munch [(V_A F + 24 * islot + 208, V_A F + 24 * islot + 216)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           VAT psegsAS m1 (V_A F) (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257)))) ->
           IN09 F FB RNG (hs09 d slot z ds (Z.land hnv (-257))) s m1
             (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257)))) sv hw p q
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1
           /\ room09 d0 21 (hs09 d slot z ds (Z.land hnv (-257)))
           /\ nthN slot (pws (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257))))) 0 = pv).

  

  Hypothesis PRIME09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (n : Z) (z : zstrm) (ds ds2 : deflate_state) (pv bm u rcv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG (hs09 d slot z ds n) s m c sv hw p q -> room09 d0 21 (hs09 d slot z ds n) ->
    nthN slot (pws c) 0 = pv -> (slot < 16)%N -> frm0 fc -> 0 <= bm < 18 -> 0 <= u < 2^16 ->
    (dcheck ds = false -> ds_pending ds = 0) ->
    (dcheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    dprime14 ds bm u = (ds2, rcv) ->
    evtFA psegsAS RNG
      (fun ms' => -2^31 <= rcv < 2^31
                  /\ in_post09 F FB RNG d0 (hs09 d slot z ds2 n) s m c sv hw p q (wz 2) SA9_RET_PRIME
                       s6 s7 s8 s9 s10 s11 (wz rcv) ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA9_RET_PRIME) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz bm) (wz u)
             a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_deflatePrime) fc None m (seg_rom psegsAS)).

   
  Hypothesis NOTE09 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (bm u rcv pend pbits : Z)
      (t0 t1 t2 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG d s m c sv hw p q -> room09 d0 21 d ->
    0 <= bm < 18 -> 0 <= u < 2^16 -> -2^31 <= rcv < 2^31 -> 0 <= pend < 2^31 -> 0 <= pbits < 2^31 -> frm0 fc ->
    implMDA RNG (mNT09 bm u rcv pend pbits d) s
      (fun r s' RNG' ms' => nt_post09 F FB RNG d0 m c sv hw p q (wz rcv) s6 s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz rcv) (wz SA9_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA9_FMT)
             (wz bm) (wz u) (wz rcv) (wz pend) (wz pbits) a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

  

  Hypothesis LRDU09 :
    forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF;
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds);
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n |} ->
      Z.land n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.INIT_STATE
      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.GZIP_STATE.
  Hypothesis XKKEEP09 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC09 : forall m : mem, exit_kitA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m.

   
  Lemma implMDA_bindD09 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run09 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_seq09 : forall {A} RNG (c : Monad.M PStateA A) s Q (P : machine_state -> Prop) ms,
    evtFA psegsAS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q P ms H K. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'. exact (K ms' H').
  Qed.
  Lemma implMDA_prefix09 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q ms H. eapply implMDA_seq09; [exact H|]. intros ms' H'. exact H'. Qed.
  Lemma implMDA_pure09 : forall {A B} RNG (f : MDA A) (g : DS -> A * DS) (k : A -> MDA B) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    implMDA RNG (k (fst (g d)) (snd (g d))) s Q ms ->
    implMDA RNG (bindD f k d) s Q ms.
  Proof.
    intros A B RNG f g k d s Q ms RUN H.
    eapply (implMDA_bindD09 RNG f k d s (fun r s' RNG' ms' => r = g d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run09 RNG f g d s _ ms RUN). apply evtF_doneA. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. cbn [fst snd] in H. exact H.
  Qed.

   
  Lemma presFA_trans09 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma minvc_meminv09 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.
  Lemma minvc_glob09 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> glob_shzSA m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                          & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact GLOB.
  Qed.
  Lemma hn_num09 : forall F FB sv, ctx09 F FB sv -> 0 <= ac_s1 F /\ ac_s1 F + 120 <= 2^64 /\ ac_s1 F mod 8 = 0.
  Proof.
    intros F FB sv (AOK & ESP & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & _).
    assert (AT : 0 <= ATOP).
    { pose proof ATOP_range as (R & _). assert (M0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia. }
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    split; [lia|]. split; [lia|]. clear - A32 ESP. Z.div_mod_to_equations. lia.
  Qed.
  Lemma rng_hn09 : forall F FB sv RNG, ctx09 F FB sv -> fpA F RNG -> rng RNG (ac_s1 F + 112) 8.
  Proof.
    intros F FB sv RNG (AOK & ESP & _) (FP1 & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & A6 & A7 & ATP & _).
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia].
  Qed.
  Lemma rng_v09 : forall F RNG, fpA F RNG ->
    rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE)).
  Proof. intros F RNG (_ & _ & _ & _ & _ & FV & FS & _). split; [exact FV| exact FS]. Qed.

  Lemma post09 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (hw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st09 F FB RNGx dx sx mx sv hw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room09 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 9%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & ((lo & mid & DFx) & _) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame09 k d dx MFx K).
  Qed.

   
  Lemma bail09 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (cx : vmc)
      (sv : list word) (hw p q : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    ctx09 F FB sv -> fpk (ac_L F) RNG RNGx -> IN09 F FB RNGx dx sx mx cx sv hw p q -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room09 d k dx -> 0 <= k <= 64 ->
    evtFA psegsAS RNGx
      (fun ms' => fpk (ac_L F) RNG RNGx
                  /\ arm_postSA librep hp AI F FB 9%N d m sv (wz (ac_gp F)) (wz RATP_A) (rc0, dx) sx RNGx ms')
      (MS (arm_regsSA F FB (wz rc0) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
          FRx (wz SA9_BAIL) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros CTX FK INx FRMx RC PRx RMx K.
    destruct (UNSCOPE09 F FB RNGx dx sx mx cx sv hw p q CTX INx) as (e58 & e60 & USF0 & USF1 & UMI & UC58 & UC60 & UR58 & UR60 & UCL).
    unfold arm_regsSA.
    eapply (sa9_bail FRx fcx (shadow_of FB) _ RNGx e58 e60 mx);
      [exact USF0| exact USF1| exact UMI| exact UC58| exact UC60| exact UR58| exact UR60|].
    intros mE MUE WME MIE CE58 CE60 yE. apply evtF_doneA.
    destruct (UCL mE MUE WME MIE CE58 CE60) as [SE PRE'].
    eapply (post09 F FB RNG RNGx d dx sx m mE sv hw _ _ rc0 k);
      [exact FK| exists cx; exact SE| exact FRMx| exact RC| exact (presFA_trans09 _ _ _ _ _ PRx PRE')| exact RMx| exact K].
  Qed.

  

  Ltac prime09 F FB RNG d m sv hw CTX RNG4 d4 s4 FK04 slot pv u UR BMR NPW INJ PRJ RMJ FRMJ z1 ds1 n1 mJ cJ pJ qJ FRJ fcJ
               PENDJ STATJ :=
    let MEMIJ := fresh "MEMIJ" in let FPAJ := fresh "FPAJ" in let JF0 := fresh "JF0" in let JF1 := fresh "JF1" in
    let JL1 := fresh "JL1" in let JL2 := fresh "JL2" in let JRL1 := fresh "JRL1" in let JRL2 := fresh "JRL2" in
    let JHN := fresh "JHN" in let JZ := fresh "JZ" in
    destruct (OPEN09 F FB RNG4 (hs09 d4 slot z1 ds1 n1) s4 mJ cJ sv hw pJ qJ CTX INJ)
      as (MEMIJ & FPAJ & JF0 & JF1 & JL1 & JL2 & JRL1 & JRL2 & JHN & JZ);
    apply implMDA_prefix09; unfold arm_regsSA;
    eapply (sa9_s6 FRJ fcJ FB _ RNG4 pJ qJ mJ); [exact JF0| exact JF1| exact MEMIJ| exact JL1| exact JL2| exact JRL1| exact JRL2|];
    let mK := fresh "mK" in let MUK := fresh "MUK" in let WMK := fresh "WMK" in let MIK := fresh "MIK" in
    let KL1 := fresh "KL1" in let KL2 := fresh "KL2" in let INK := fresh "INK" in let PRJK := fresh "PRJK" in
    intros mK MUK WMK MIK KL1 KL2; apply evtF_doneA;
    destruct (JZ mK MUK WMK MIK KL1 KL2) as [INK PRJK];
    let ds2 := fresh "ds2" in let rcp := fresh "rcp" in let EPR := fresh "EPR" in
    lazymatch goal with |- context [dprime14 ?a ?b ?c] => destruct (dprime14 a b c) as [ds2 rcp] eqn:EPR end;
    cbv beta iota zeta;
    eapply implMDA_seq09;
    [ eapply (PRIME09 F FB RNG4 d d4 s4 mK cJ sv hw (wz 0) (wz 0) slot n1 z1 ds1 ds2 pv _ u rcp);
        [exact CTX| exact INK| exact RMJ| exact NPW| assumption| exact FRMJ| exact BMR| exact UR| exact PENDJ| exact STATJ| exact EPR] |];
    let msL := fresh "msL" in let RCL := fresh "RCL" in let fcL := fresh "fcL" in let mL := fresh "mL" in
    let RTL := fresh "RTL" in let FRML := fresh "FRML" in let PRKL := fresh "PRKL" in let INL := fresh "INL" in
    let RML := fresh "RML" in let FRL := fresh "FRL" in
    intros msL (RCL & fcL & mL & RTL & FRML & PRKL & INL & RML);
    destruct RTL as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FRL & ->);
    apply implMDA_prefix09; unfold arm_regsSA;
    eapply (sa9_s7 FRL fcL _ RNG4 mL); apply evtF_doneA;
    let prc2 := fresh "prc2" in let pend2 := fresh "pend2" in let pbits2 := fresh "pbits2" in let EP2 := fresh "EP2" in
    lazymatch goal with |- context [dpend14 ?a] => destruct (dpend14 a) as [[prc2 pend2] pbits2] eqn:EP2 end;
    cbv beta iota zeta;
    eapply implMDA_seq09;
    [ eapply (PEND09b F FB RNG4 d d4 s4 mL cJ sv hw (wz 0) (wz 0) slot n1 z1 ds2 pv (wz rcp) prc2 pend2 pbits2);
        [exact CTX| exact INL| exact RML| exact NPW| assumption| exact FRML| exact EP2] |];
    let msM := fresh "msM" in let PDM := fresh "PDM" in let PBM := fresh "PBM" in let yM := fresh "yM" in
    let fcM := fresh "fcM" in let mM := fresh "mM" in let RTM := fresh "RTM" in let FRMM := fresh "FRMM" in
    let PRLM := fresh "PRLM" in let INM := fresh "INM" in let RMM := fresh "RMM" in let FRM' := fresh "FRM'" in
    intros msM (PDM & PBM & yM & fcM & mM & RTM & FRMM & PRLM & INM & RMM);
    destruct RTM as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FRM' & ->);
     
    eapply (implMDA_pure09 RNG4 _ (fun d0 : DS => (tt, hs09 d0 slot z1 ds2 n1))); [intros ?; reflexivity|];
    cbn [fst snd]; cbv beta;
    let MEMIM := fresh "MEMIM" in let FPAM := fresh "FPAM" in let MF0 := fresh "MF0" in let MF1 := fresh "MF1" in
    let ML1 := fresh "ML1" in let ML2 := fresh "ML2" in let MRL1 := fresh "MRL1" in let MRL2 := fresh "MRL2" in
    let MHN := fresh "MHN" in let MZ := fresh "MZ" in
    destruct (OPEN09 F FB RNG4 (hs09 d4 slot z1 ds2 n1) s4 mM cJ sv hw (wz pend2) (wz pbits2) CTX INM)
      as (MEMIM & FPAM & MF0 & MF1 & ML1 & ML2 & MRL1 & MRL2 & MHN & MZ);
    apply implMDA_prefix09; unfold arm_regsSA;
    eapply (sa9_s8 FRM' fcM (V_A F) FB _ RNG4 pend2 pbits2 mM);
      [exact MF0| exact MF1| exact PDM| exact PBM| exact ML1| exact ML2| exact MRL1| exact MRL2|];
    apply evtF_doneA;
    eapply implMDA_bindD09;
    [ eapply (NOTE09 F FB RNG4 d (hs09 d4 slot z1 ds2 n1) s4 mM cJ sv hw (wz pend2) (wz pbits2) _ u rcp pend2 pbits2);
        [exact CTX| exact INM| exact RMM| exact BMR| exact UR| exact RCL| exact PDM| exact PBM| exact FRMM] |];
    let dN := fresh "dN" in let sN := fresh "sN" in let RNGN := fresh "RNGN" in let msN := fresh "msN" in
    let FKN := fresh "FKN" in let yN := fresh "yN" in let fcN := fresh "fcN" in let mN := fresh "mN" in
    let RTN := fresh "RTN" in let FRMN := fresh "FRMN" in let INN := fresh "INN" in let PRMN := fresh "PRMN" in
    let RMN := fresh "RMN" in let FRN := fresh "FRN" in let cN := fresh "cN" in
    cbv beta; intros [] dN sN RNGN msN (FKN & yN & fcN & mN & cN & RTN & FRMN & INN & PRMN & RMN);
    destruct RTN as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FRN & ->);
     
    apply (implMDA_run09 RNGN _ (fun d0 : DS => (rc_okZ rcp, d0))); [intros ?; reflexivity|];
    unfold arm_regsSA;
    eapply (sa9_s9 FRN fcN _ RNGN rcp mN); [exact RCL|];
    eapply (bail09 F FB RNG RNGN d dN sN m mN cN sv hw (wz pend2) (wz pbits2) (rc_okZ rcp) 22);
      [ exact CTX
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FKN)
      | exact INN | exact FRMN | exact (rc_okZ_range09 rcp)
      | exact (presFA_trans09 _ _ _ _ _ (presFA_trans09 _ _ _ _ _ (presFA_trans09 _ _ _ _ _
                 (presFA_trans09 _ _ _ _ _ PRJ PRJK) PRKL) PRLM) PRMN)
      | exact RMN | lia ].

   
  Theorem sa9_core :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 9%N.
  Proof.
    unfold arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 9%N d) with (zstepS 9%N d).
    rewrite Z09S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_prime.
    rewrite <- sa9_entry_arm.
    assert (CTX : ctx09 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (hn_num09 F FB sv CTX) as (S0 & SB & S8).
    pose proof (rng_hn09 F FB sv RNG CTX FPA) as RH.
    assert (MEMI : mem_inv psegsAS m) by (destruct MI as (c0 & MC0); exact (minvc_meminv09 _ _ _ _ _ _ MC0)).
    destruct (STORE09 F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & N0 & ST1).
    assert (RM0 : room09 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
     
    apply implMDA_prefix09. unfold arm_regsSA.
    eapply (sa9_s0 FR fc (ac_s1 F) _ RNG w0 m); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply evtF_doneA.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
    pose proof S1 as (c1 & _ & MC1 & _).
    pose proof (XKLOC09 m1 (XKKEEP09 (arm_ctxA F FB) (winArmSA F FB) m m1 XK PR01 (minvc_glob09 _ _ _ _ _ _ MC1))) as LOC1.
    eapply implMDA_bindD09.
    { eapply (WD09 F FB RNG d s m1 sv); [exact CTX| exact S1| exact RM0| exact (conj LOC1 (XKKEEP09 (arm_ctxA F FB) (winArmSA F FB) m m1 XK PR01 (minvc_glob09 _ _ _ _ _ _ MC1)))| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wd_post09 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    pose proof (presFA_trans09 _ _ _ _ _ PR01 PR2) as PR02.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| cbn in WRES; rewrite WRES; lia]. }
     
    assert (LP2 : 0 < zlength (d_prog d2)).
    { destruct RM2 as ((rr & lp) & gz & mf & di). rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ mf). exact lp. }
    destruct (RD09 F FB RNG2 d2 s2 m2 c2 sv hw2 CTX S2 LP2)
      as (P & VATc & PBc & MEMI2 & PREc & PLPc & SZVc & SZPc & RVc & RPc & FVc & FVSc & FPc & FPSc & EU8 & U8R & RMK & WK & RDC).
    assert (EB : Z.of_N (fst (ch09 18 d2)) = u8_val c2 P mod 18).
    { unfold ch09. cbn [fst]. change ((18 =? 0)%N) with false. cbv iota.
      rewrite N2Z.inj_mod, Z2N.id by (rewrite EU8; lia). rewrite EU8. reflexivity. }
    assert (BMR : 0 <= u8_val c2 P mod 18 < 18) by (apply Z.mod_pos_bound; lia).
    eapply (implMDA_pure09 RNG2 _ (ch09 18)); [intros s0; reflexivity|]. cbv beta.
    apply implMDA_prefix09. unfold arm_regsSA.
    eapply (sa9_s1 FR2 fc2 (V_A F) FB _ RNG2 c2 P m2);
      [exact VATc| exact PBc| exact MEMI2| exact PREc| exact PLPc| exact SZVc| exact SZPc| exact RVc| exact RPc
      | exact FVc| exact FVSc| exact FPc| exact FPSc|].
    intros m3 y11 y12 y13 VAT3 PB3 MI3 SZV3 SZP3 MU3 WM3. apply evtF_doneA.
    destruct (RDC m3 VAT3 PB3 MI3 SZV3 SZP3 MU3 WM3) as [S3 PR23].
    pose proof (presFA_trans09 _ _ _ _ _ PR02 PR23) as PR03.
    eapply implMDA_bindD09.
    { eapply (U16_09 F FB RNG2 d (snd (ch09 18 d2)) s2 m3 (vset_pc c2 (u8_pc c2)) sv hw2 w pv);
        [exact CTX| exact S3| exact (RMK d 21 RM2)| exact (WK w pv WRES)| exact FRM2]. }
    cbv beta. intros u d4 s4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold u16_post09 in PO4.
    destruct PO4 as (FK4 & fc4 & m4 & c4 & RT4 & FRM4 & S4 & PR4 & RM4 & WRES4 & UR).
    destruct RT4 as (ra4 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR4 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK4) as FK04.
    pose proof (presFA_trans09 _ _ _ _ _ PR03 PR4) as PR04.
    cbv beta zeta. rewrite ?EB.
     
    destruct (SCOPE09 F FB RNG4 d4 s4 m4 c4 sv hw2 CTX S4)
      as (b58 & b60 & w1 & w2 & F0 & F1 & SF0 & SF1 & AP & MEMI4 & C58 & L1 & C60 & L2 & R58 & RL1 & R60 & RL2 & SCL).
    apply implMDA_prefix09. unfold arm_regsSA.
    eapply (sa9_s2 FR4 fc4 FB (shadow_of FB) _ RNG4 b58 b60 w1 w2 m4);
      [exact F0| exact F1| exact SF0| exact SF1| exact AP| exact MEMI4| exact C58| exact L1| exact C60| exact L2
      | exact R58| exact RL1| exact R60| exact RL2|].
    intros m5 MU5 WM5 MI5 C58' L1' C60' L2'.
    destruct (SCL m5 MU5 WM5 MI5 C58' L1' C60' L2') as [IN5 PR45].
    pose proof (presFA_trans09 _ _ _ _ _ PR04 PR45) as PR05.
    eapply (sa9_n FR4 fc4 _ RNG4 pv m5); [exact PVR| |].
    -  
      intros PV0. destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES4 as (X & _); exfalso; lia|].
      apply evtF_doneA. cbv beta iota zeta.
      apply (implMDA_run09 RNG4 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      eapply (bail09 F FB RNG RNG4 d d4 s4 m m5 c4 sv hw2 (wz 0) (wz 0) DSL_SKIP 21);
        [exact CTX| exact FK04| exact IN5| exact FRM4| unfold DSL_SKIP; lia| exact PR05| exact RM4| lia].
    -  
      intros PNZ. destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES4)].
      apply evtF_doneA. cbv beta iota zeta.
      destruct (dpend14 ds) as [[prc0 pend0] pbits0] eqn:EP0. cbv beta iota zeta.
      pose proof WRES4 as (PVP & HWE & SLT4 & HNR & NTH4 & NPW).
      eapply implMDA_seq09.
      { eapply (PEND09a F FB RNG4 d d4 s4 m5 c4 sv hw2 (wz 0) (wz 0) slot hnv z ds pv prc0 pend0 pbits0);
          [exact CTX| exact IN5| exact WRES4| exact RM4| exact FRM4| exact EP0]. }
      intros ms6 (PDR & PBR & y6 & fc6 & m6 & RT6 & FRM6 & PR56 & IN6 & RM6).
      destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
      pose proof (presFA_trans09 _ _ _ _ _ PR05 PR56) as PR06.
      destruct (OPEN09 F FB RNG4 (hs09 d4 slot z ds hnv) s4 m6 c4 sv hw2 (wz pend0) (wz pbits0) CTX IN6)
        as (MEMI6 & FPA6 & OF0 & OF1 & OL1 & OL2 & ORL1 & ORL2 & OHN & OZ).
      rewrite HWE in OHN.
       
      apply implMDA_prefix09. unfold arm_regsSA.
      eapply (sa9_s3 FR6 fc6 (ac_s1 F) FB _ RNG4 pv hnv pend0 m6);
        [exact S0| exact SB| exact OF0| exact OF1| exact HNR| lia
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.c8_cb8S psegsAS m6 _ _ OHN)
        | exact OL1| exact (rng_hn09 F FB sv RNG4 CTX FPA6)| exact ORL1| |].
      +  
        intros NEED. apply evtF_doneA.
        lazymatch goal with |- context [orb (negb ?a) (negb ?b)] =>
          replace (orb (negb a) (negb b)) with true by (symmetry; exact NEED) end.
        cbv beta iota zeta.
        destruct (dreset14 ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER. cbv beta iota zeta.
        eapply implMDA_seq09.
        { eapply (RESET09 F FB RNG4 d d4 s4 m6 c4 sv hw2 (wz pend0) (wz pbits0) slot hnv z ds dsr zr pv);
            [exact CTX| exact IN6| exact RM6| exact NPW| exact SLT4| exact FRM6| exact ER]. }
        intros ms7 (RCR & STAT & fc7 & m7 & RT7 & FRM7 & PR67 & IN7 & RM7).
        destruct RT7 as (ra7 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR7 & ->).
        pose proof (presFA_trans09 _ _ _ _ _ PR06 PR67) as PR07.
        destruct (OPEN09 F FB RNG4 (hs09 d4 slot (zr_strm zr) dsr hnv) s4 m7 c4 sv hw2 (wz pend0) (wz pbits0) CTX IN7)
          as (MEMI7 & FPA7 & PF0 & PF1 & PL1 & PL2 & PRL1 & PRL2 & PHN & PZ).
        rewrite HWE in PHN.
        apply implMDA_prefix09. unfold arm_regsSA.
        eapply (sa9_s4 FR7 fc7 (ac_s1 F) _ RNG4 (zr_rc zr) hnv m7);
          [exact S0| exact SB| exact S8| exact RCR| exact HNR| exact MEMI7| exact PHN| exact (rng_hn09 F FB sv RNG4 CTX FPA7)| |].
        *  
          intros RNZ. apply evtF_doneA.
          lazymatch goal with |- context [if negb (?x =? ?y) then _ else _] =>
            replace (x =? y) with false by (symmetry; apply Z.eqb_neq; exact RNZ) end.
          cbn [negb]. cbv beta iota.
          eapply (implMDA_pure09 RNG4 _ (fun d0 : DS => (tt, hs09 d0 slot (zr_strm zr) dsr hnv))); [intros s0; reflexivity|].
          cbn [fst snd]. cbv beta.
          apply (implMDA_run09 RNG4 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
          eapply (bail09 F FB RNG RNG4 d _ s4 m m7 c4 sv hw2 (wz pend0) (wz pbits0) DSL_SKIP 21);
            [exact CTX| exact FK04| exact IN7| exact FRM7| unfold DSL_SKIP; lia| exact PR07| exact RM7| lia].
        *  
          intros RZ y10.
          destruct (HSET09 F FB RNG4 d d4 s4 m7 c4 sv hw2 (wz pend0) (wz pbits0) slot hnv (zr_strm zr) dsr pv
                      CTX IN7 RM7 NPW ltac:(lia) SLT4 HNR)
            as (islot & VATc7 & WFc7 & SHZc7 & V0 & VH & FIND & STO).
          pose proof (rng_v09 F RNG4 FPA7) as (FV & FS).
          eapply (sa9_loop FR7 fc7 (V_A F) 16%nat _ RNG4 0 pv (Z.land hnv (-257)) c4 m7);
            [exact VATc7| exact WFc7| exact V0| exact VH| exact SHZc7| exact FV| exact FS| lia| reflexivity| lia| lia| |].
          -- intros HN. exfalso. rewrite FIND in HN. discriminate HN.
          -- intros slot' z10 z12 z16 HS. rewrite FIND in HS. injection HS as <-.
             destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA_some _ _ _ _ _ FIND) as (L0 & L1'' & n0 & NTH).
             eapply (sa9_found FR7 fc7 (V_A F) _ RNG4 m7 islot pv n0 (Z.land hnv (-257)) c4);
               [exact VATc7| exact WFc7| exact V0| exact VH| exact MEMI7| exact SHZc7| exact FV| exact FS| lia| exact NTH
               | exact (land_m257_range09 hnv HNR)|].
             intros m8 MU8 WM8 MI8 VAT8 w10 w12. apply evtF_doneA.
             destruct (STO (STAT RZ) n0 m8 NTH MU8 WM8 MI8 VAT8) as (IN8 & PR78 & RM8 & NPW8).
             pose proof (presFA_trans09 _ _ _ _ _ PR07 PR78) as PR08.
             lazymatch goal with |- context [if negb (?x =? ?y) then _ else _] =>
               replace (x =? y) with true by (symmetry; apply Z.eqb_eq; exact RZ) end.
             cbn [negb]. cbv beta iota.
              
             assert (PEND1 : dcheck dsr = false -> ds_pending dsr = 0).
             { intros _.
               first [ exact (reset14_pending0A9 ds (mkZCall [] 0 z) dsr zr ER RZ) | dbgP "A09_PEND1"; fail 1 ]. }
             assert (STAT1 : dcheck dsr = false -> ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
             { intros _. first [ exact (STAT RZ) | dbgP "A09_STAT1"; fail 1 ]. }
             prime09 F FB RNG d m sv hw2 CTX RNG4 d4 s4 FK04 slot pv u UR BMR NPW8 IN8 PR08 RM8 FRM7
                     (zr_strm zr) dsr (Z.land hnv (-257)) m8
                     (vset_h c4 (kset_nth (Z.to_nat islot) (mv_h c4) (3, pv, Z.land hnv (-257))))
                     (wz pend0) (wz pbits0) FR7 fc7 PEND1 STAT1.
      +  
        intros NEED y10. apply evtF_doneA.
        lazymatch goal with |- context [orb (negb ?a) (negb ?b)] =>
          replace (orb (negb a) (negb b)) with false by (symmetry; exact NEED) end.
        cbv beta iota zeta.
        lazymatch goal with |- context [if negb (?x =? ?y) then _ else _] =>
          replace (x =? y) with true by reflexivity end.
        cbn [negb]. cbv beta iota.
        

        pose proof NEED as NF. cbv zeta in NF.
        apply orb_false_iff in NF as [UZ PZ0]. apply negb_false_iff in UZ. apply negb_false_iff in PZ0.
        apply Z.eqb_eq in UZ. apply Z.eqb_eq in PZ0.
        assert (PEND0 : dcheck ds = false -> ds_pending ds = 0).
        { intros CHK.
          first [ exact (pend_check14A9 ds prc0 pend0 pbits0 EP0 CHK PZ0) | dbgP "A09_PEND0"; fail 1 ]. }
        assert (STAT0 : dcheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE).
        { intros _. pose proof S4 as (_ & MC4 & _).
          destruct MC4 as (LA4 & LBL4 & errv4 & _ & _ & _ & _ & _ & _ & LR4 & _).
          first [ exact (LRDU09 m4 d4 (pws c4) LA4 LBL4 slot z ds hnv LR4 SLT4 NTH4 UZ) | dbgP "A09_STAT0"; fail 1 ]. }
        prime09 F FB RNG d m sv hw2 CTX RNG4 d4 s4 FK04 slot pv u UR BMR NPW IN6 PR06 RM6 FRM6
                z ds hnv m6 c4 (wz pend0) (wz pbits0) FR6 fc6 PEND0 STAT0.
  Qed.

   
  Theorem SA_A09_proof :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg.SA_A09.SA_A09_stmt RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf
      zser_gz zser_fd librep hp AI exit_kitA.
  Proof. exact sa9_core. Qed.
End Arm09SA.
