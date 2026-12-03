(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import PrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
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
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition frame09 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAUS m (ac_s1 F + 112) [C8 hw].
  Definition st09c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame09 F FB sv hw m /\ dfkA FB m.
  Definition st09 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st09c F FB RNG d s m c sv hw.
  Definition room09 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret09 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).
   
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
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room09 d 21 d' /\ wres09 w d' c' pv hw.
  Definition u16_post09 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (hw : word)
      (w : option defh) (pv : Z) (s6 s7 s8 s9 s10 s11 : word)
      (u : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret09 F FB (wz 2) SA9_RET_U16 (wz u) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st09c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room09 d0 21 d' /\ wres09 w d' c' pv hw /\ 0 <= u < 2^16.
   
  Definition in_post09 (F : actxA) (FB : Z) (RNG : footprint) (d0 dx : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw p q rcw : word) (RET : Z) (s6 s7 s8 s9 s10 s11 : word) (a0 : word) (ms' : machine_state) : Prop :=
    exists (fc' : bv 32) (m' : mem),
      ret09 F FB rcw RET a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
      /\ IN09 F FB RNG dx s m' c sv hw p q /\ room09 d0 21 dx.
  Definition nt_post09 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (c : vmc) (sv : list word)
      (hw p q rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret09 F FB rcw SA9_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ IN09 F FB RNG' d' s' m' c' sv hw p q
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room09 d0 22 d'.

End Arm09SA.
