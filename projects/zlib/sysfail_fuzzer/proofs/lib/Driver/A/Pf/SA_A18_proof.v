(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_A18.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit SA_A18_walk.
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
#[local] Abbreviation evtFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation evtF_doneA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation fpk_trans := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation infh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh.
#[local] Abbreviation mdl_hd_new := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_new.
#[local] Abbreviation mdl_ib_put := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_put.
#[local] Abbreviation mdl_hd_put := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put.
#[local] Abbreviation mdl_hstore := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
#[local] Abbreviation LOCALE_OK_SA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA.
Local Notation wz z := (Z_to_bv 64 z).
Lemma mf_arm_frame18 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.
Lemma max_eq18 : forall (ok : bool) (p : Z) (e : N) (ez : Z), Z.of_N e = ez ->
  (ok = true -> 0 < p < 2^64) -> (ok = false -> p = 0) -> (if ok then Z.of_N e else 0) = max18A p ez.
Proof.
  intros ok p e ez E T F0. unfold max18A. destruct ok.
  - pose proof (T eq_refl) as P. replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; lia). exact E.
  - rewrite (F0 eq_refl). reflexivity.
Qed.
Lemma buf_range18 : forall (ok : bool) (p : Z), (ok = true -> 0 < p < 2^64) -> (ok = false -> p = 0) -> 0 <= p < 2^64.
Proof. intros ok p T F0. destruct ok; [pose proof (T eq_refl); lia| rewrite (F0 eq_refl); lia]. Qed.
Section Arm18SA.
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
  Variable G18 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> word -> N -> Z -> zstrm -> inflate_state
                 -> Z -> Z -> list (Z * Z) -> Prop.
  Variable H18 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> zstrm -> inflate_state
                 -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop.
  Variable N18 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z
                 -> Prop.
  Variables kW kN : Z.
  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.
  Definition mWI18 : MDA (option infh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf dmA dfA psa_so set_so_psa.
  Definition mZA18 (n : N) : MDA bool := DslPrimD.dsl_zalloc dmA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz n.
  Definition mBD18 (cap : N) : MDA N := DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz cap.
  Definition mNT18 (hn me mn mc rcv : Z) : MDA unit :=
    znote psa_so set_so_psa
      (DslBytes.s "inf_header wb="%string ++ DslBytes.sdecZ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hn)
       ++ DslBytes.s " emax="%string ++ DslBytes.udecZ me ++ DslBytes.s " nmax="%string ++ DslBytes.udecZ mn
       ++ DslBytes.s " cmax="%string ++ DslBytes.udecZ mc ++ DslBytes.s " rc="%string ++ DslBytes.sdecZ rcv
       ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl).
  Definition mIH18 (hid : Z) : MDA Z :=
    bindD DslPrimD.tget (fun t : zt => bindD (DslPrimD.tput (zt_set_ihdr t hid)) (fun _ : unit => ret DSL_OK)).
  Definition ctx18 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition frame18 (F : actxA) (FB : Z) (sv : list word) (w72 w80 hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m)
    /\ rw_cells psegsAS m (ac_s1 F + 72) [C8 w72] /\ rw_cells psegsAS m (ac_s1 F + 80) [C8 w80]
    /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 hw].
  Definition st18c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (w72 w80 hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame18 F FB sv w72 w80 hw m /\ dfkA FB m
    /\ mem_inv psegsAS m /\ glob_shzSA m.
  Definition st18 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists (c : vmc) (w72 w80 : word), st18c F FB RNG d s m c sv w72 w80 hw.
  Definition room18 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret18 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
  Definition src18 (d : DS) (c : vmc) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hn /\ (slot < 16)%N /\ 0 <= hn < 2^64
    /\ DslBytes.nthN slot (d_h d) h_empty
       = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
    /\ DslBytes.nthN slot (pws c) 0 = pv.
  Definition wi_post18 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option infh) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc) (w72 w80 : word),
         ret18 F FB (wz 2) SA18_RET_WI (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st18c F FB RNG' d' s' m' c' sv w72 w80 hw
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room18 d kW d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hn, z, st) => src18 d' c' slot hn z st pv hw
            end.
  Definition zas_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word) (hw : word)
      (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv : Z) (s6 s8 s9 s10 s11 : word)
      (ok : bool) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (hb : Z) (fc' : bv 32) (m' : mem),
         ret18 F FB (wz 2) SA18_RET_ZA1 (wz hb) s6 (wz pv) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc'
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room18 d0 k d'
         /\ if ok then 0 < hb < 2^64 /\ exists w80 : word, G18 F FB RNG' d' s' m' sv w80 slot hn z st pv hb []
            else hb = 0 /\ st18 F FB RNG' d' s' m' sv hw.
  Definition bd_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word) (w80 : word)
      (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)) (cap : N) (RET : Z)
      (rcw s6 s7 s8 s9 s10 : word)
      (r : N) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (u : Z) (fc' : bv 32) (m' : mem),
         ret18 F FB rcw RET (wz u) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc' /\ 0 <= u < 65536 /\ Z.of_N r = u mod (Z.of_N cap + 1)
         /\ mem_inv psegsAS m' /\ rng RNG' AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
         /\ G18 F FB RNG' d' s' m' sv w80 slot hn z st pv hb bl
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room18 d0 k d'.
  Definition zab_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word) (w80 : word)
      (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)) (nz : Z) (RET : Z)
      (rcw s6 s7 s8 s9 s10 : word)
      (ok : bool) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (q : Z) (fc' : bv 32) (m' : mem),
         ret18 F FB rcw RET (wz q) s6 s7 s8 s9 s10 (wz SHB) fc' m' ms'
         /\ frm0 fc'
         /\ (if ok then 0 < q < 2^64 else q = 0)
         /\ G18 F FB RNG' d' s' m' sv w80 slot hn z st pv hb (bl ++ [(q, nz)])
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room18 d0 k d'.
  Definition igh_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (d : DS) (s : PStateA) (m : mem)
      (sv : list word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (hb pe pn pc me mn mc : Z) (h : gz_header)
      (rcw : word) (ms' : machine_state) : Prop :=
    exists (rcv : Z) (fc' : bv 32) (m' : mem) (hid : Z) (d1 d2 d3 dF : DS) (st' : inflate_state) (h' : gz_header),
      ret18 F FB rcw SA18_RET_IGH (wz rcv) (wz hb) (wz pc) (wz me) (wz mc) (wz mn) (wz SHB) fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ (forall s0 : PStateA, mdl_hd_new h d s0 = mret (hid, d1) s0)
      /\ (forall s0 : PStateA,
            mdl_ib_put hid {| ib_extra := gzh_extra h; ib_name := gzh_name h; ib_comm := gzh_comment h |} d1 s0
            = mret (tt, d2) s0)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflateGetHeader_m st hid h = (st', rcv, h')
      /\ (forall s0 : PStateA, mdl_hd_put hid h' d2 s0 = mret (tt, d3) s0)
      /\ (forall s0 : PStateA,
            mdl_hstore slot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF (ZO_inf z st') hn d3 s0 = mret (tt, dF) s0)
      /\ mem_inv psegsAS m' /\ rw_cells psegsAS m' (ac_s1 F + 112) [C8 (wz hn)] /\ rng RNG (ac_s1 F + 112) 8
      /\ 0 <= hn < 2^64
      /\ N18 F FB RNG dF s m' sv hn hb pe pn pc me mn mc hid
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ room18 d0 k dF.
  Definition nt_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word)
      (hn hb pe pn pc me mn mc hid rcv : Z)
      (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret18 F FB (wz rcv) SA18_RET_NOTE a0 (wz hb) (wz pc) (wz me) (wz mc) (wz mn) (wz SHB) fc' m' ms'
         /\ frm0 fc'
         /\ N18 F FB RNG' d' s' m' sv hn hb pe pn pc me mn mc hid
         /\ (exists hw' : word, st18 F FB RNG' d' s' m' sv hw')
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room18 d0 (k + kN) d'.
  Hypothesis Z18S : zstepS 18%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header dmA dfA psa_so set_so_psa.
  Hypothesis KROOM18 : 0 <= kW /\ 0 <= kN /\ kW + kN <= 64.
  Hypothesis OUT18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx18 F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      mem_inv psegsAS m /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 w0] /\ rng RNG (ac_s1 F + 112) 8
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st18 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
  Hypothesis WINF18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> st18 F FB RNG d s m sv (wz 0) -> room18 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWI18 d) s
      (fun r s' RNG' ms' => wi_post18 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA18_RET_WI) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_want_inf) fc None m (seg_rom psegsAS)).
  Hypothesis ZAS18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (w72 w80 hw : word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv k : Z) (n : N)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> st18c F FB RNG d s m c sv w72 w80 hw -> room18 d0 k d -> 0 <= k -> frm0 fc ->
    src18 d c slot hn z st pv hw -> Z.of_N n = 80 ->
    implMDA RNG (mZA18 n d) s
      (fun r s' RNG' ms' => zas_post18 F FB RNG d0 k m sv hw slot hn z st pv s6 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA18_RET_ZA1) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 80)
             a2 a3 a4 a5 a6 a7 s6 (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_zalloc) fc None m (seg_rom psegsAS)).
  Hypothesis BND18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (w80 : word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)) (k : Z)
      (cap : N) (RET : Z)
      (rcw t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> G18 F FB RNG d s m sv w80 slot hn z st pv hb bl -> room18 d0 k d -> 0 <= k -> frm0 fc ->
    (cap = 256%N \/ cap = 128%N) -> (RET = SA18_RET_U1 \/ RET = SA18_RET_U2 \/ RET = SA18_RET_U3) ->
    implMDA RNG (mBD18 cap d) s
      (fun r s' RNG' ms' => bd_post18 F FB RNG d0 k m sv w80 slot hn z st pv hb bl cap RET rcw s6 s7 s8 s9 s10
                              (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz RET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).
  Hypothesis ZAB18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (w80 : word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)) (k : Z)
      (n : N) (nz : Z) (RET : Z)
      (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> G18 F FB RNG d s m sv w80 slot hn z st pv hb bl -> room18 d0 k d -> 0 <= k -> frm0 fc ->
    Z.of_N n = nz -> 0 < nz <= 256 -> (RET = SA18_RET_ZE \/ RET = SA18_RET_ZN \/ RET = SA18_RET_ZC) ->
    implMDA RNG (mZA18 n d) s
      (fun r s' RNG' ms' => zab_post18 F FB RNG d0 k m sv w80 slot hn z st pv hb bl nz RET rcw s6 s7 s8 s9 s10
                              (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz RET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz nz)
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_zalloc) fc None m (seg_rom psegsAS)).
  Hypothesis XNIL18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (w80 : word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)),
    G18 F FB RNG d s m sv w80 slot hn z st pv hb bl -> G18 F FB RNG d s m sv w80 slot hn z st pv hb (bl ++ [(0, 0)]).
  Hypothesis E80_18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (w80 : word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)),
    ctx18 F FB sv -> G18 F FB RNG d s m sv w80 slot hn z st pv hb bl ->
    mem_inv psegsAS m /\ rw_cells psegsAS m (ac_s1 F + 80) [C8 w80] /\ rng RNG (ac_s1 F + 80) 8
    /\ forall (m1 : mem) (pew : word), munch [(ac_s1 F + 80, ac_s1 F + 88)] m m1 -> wmono psegsAS m m1 ->
         mem_inv psegsAS m1 -> rw_cells psegsAS m1 (ac_s1 F + 80) [C8 pew] ->
         G18 F FB RNG d s m1 sv pew slot hn z st pv hb bl /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
  Hypothesis HDR18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb pe pn pc ez nz cz : Z),
    ctx18 F FB sv -> G18 F FB RNG d s m sv (wz pe) slot hn z st pv hb [(pe, ez); (pn, nz); (pc, cz)] ->
    0 <= hb /\ hb + 80 <= 2^64 /\ hb mod 8 = 0 /\ mem_inv psegsAS m
    /\ shz0 psegsAS m hb 80 /\ 0 <= shadow_of hb /\ shadow_of hb + 10 <= 2^64
    /\ (shadow_of hb + 10 <= hb \/ hb + 80 <= shadow_of hb)
    /\ (shadow_of hb + 10 <= ac_s1 F \/ ac_s1 F + 120 <= shadow_of hb)
    /\ (hb + 80 <= ac_s1 F \/ ac_s1 F + 120 <= hb)
    /\ (exists j24 j36 j40 j48 j56 j64 w72 : word,
          rw_cells psegsAS m (hb + 24) [C8 j24] /\ rw_cells psegsAS m (hb + 36) [C4 j36]
          /\ rw_cells psegsAS m (hb + 40) [C8 j40] /\ rw_cells psegsAS m (hb + 48) [C4 j48]
          /\ rw_cells psegsAS m (hb + 56) [C8 j56] /\ rw_cells psegsAS m (hb + 64) [C4 j64]
          /\ rw_cells psegsAS m (ac_s1 F + 72) [C8 w72] /\ rw_cells psegsAS m (ac_s1 F + 80) [C8 (wz pe)])
    /\ rng RNG hb 80 /\ rng RNG (shadow_of hb) 10 /\ rng RNG (ac_s1 F + 72) 16
    /\ forall m' : mem,
         munch [(hb + 24, hb + 32); (hb + 36, hb + 40); (hb + 40, hb + 48); (hb + 48, hb + 52);
                (hb + 56, hb + 64); (hb + 64, hb + 68); (ac_s1 F + 72, ac_s1 F + 80)] m m' ->
         wmono psegsAS m m' -> mem_inv psegsAS m' ->
         rw_cells psegsAS m' (hb + 24) [C8 (wz pe)] -> rw_cells psegsAS m' (hb + 36) [C4 (wz (max18A pe ez))] ->
         rw_cells psegsAS m' (hb + 40) [C8 (wz pn)] -> rw_cells psegsAS m' (hb + 48) [C4 (wz (max18A pn nz))] ->
         rw_cells psegsAS m' (hb + 56) [C8 (wz pc)] -> rw_cells psegsAS m' (hb + 64) [C4 (wz (max18A pc cz))] ->
         rw_cells psegsAS m' (ac_s1 F + 72) [C8 (wz pn)] -> rw_cells psegsAS m' (ac_s1 F + 80) [C8 (wz pe)] ->
         H18 F FB RNG d s m' sv slot hn z st pv hb pe pn pc (max18A pe ez) (max18A pn nz) (max18A pc cz)
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Hypothesis IGH18 : forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA)
      (m : mem) (sv : list word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb pe pn pc me mn mc k : Z)
      (em nm cm : N) (eok nok cok : bool) (h : gz_header)
      (rcw t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> H18 F FB RNG d s m sv slot hn z st pv hb pe pn pc me mn mc -> room18 d0 k d -> 0 <= k -> frm0 fc ->
    h = mkGZH 0 0 0 0 (if eok then Some (DslBytes.repeatN em 0) else None) 0 me
              (if nok then Some (DslBytes.repeatN nm 0) else None) mn
              (if cok then Some (DslBytes.repeatN cm 0) else None) mc 0 0 ->
    me = (if eok then Z.of_N em else 0) -> mn = (if nok then Z.of_N nm else 0) -> mc = (if cok then Z.of_N cm else 0) ->
    (eok = true -> 0 < pe < 2^64) -> (eok = false -> pe = 0) ->
    (nok = true -> 0 < pn < 2^64) -> (nok = false -> pn = 0) ->
    (cok = true -> 0 < pc < 2^64) -> (cok = false -> pc = 0) ->
    (forall ms' : machine_state,
       igh_post18 F FB RNG d0 k d s m sv slot hn z st hb pe pn pc me mn mc h rcw ms' -> evtFA psegsAS RNG Q ms') ->
    evtFA psegsAS RNG Q
      (MS (arm_regsSA F FB rcw (wz SA18_RET_IGH) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz hb) a2 (wz pe) (wz pc)
             a5 a6 a7 (wz hb) (wz pc) (wz me) (wz mc) (wz mn) (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_inflateGetHeader) fc None m (seg_rom psegsAS)).
  Hypothesis NOTE18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hn hb pe pn pc me mn mc hid k rcv : Z)
      (t0 t1 t2 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> N18 F FB RNG d s m sv hn hb pe pn pc me mn mc hid -> room18 d0 k d -> 0 <= k -> k + kN <= 64 ->
    -2^31 <= rcv < 2^31 -> frm0 fc ->
    implMDA RNG (mNT18 hn me mn mc rcv d) s
      (fun r s' RNG' ms' => nt_post18 F FB RNG d0 k m sv hn hb pe pn pc me mn mc hid rcv (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz rcv) (wz SA18_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA18_FMT)
             (wz (hn mod 256 + -64)) (wz me) (wz mn) (wz mc) (wz rcv) a7 (wz hb) (wz pc) (wz me) (wz mc) (wz mn) (wz SHB)
             t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
  Hypothesis IHDR18 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hn hb pe pn pc me mn mc hid k : Z),
    ctx18 F FB sv -> N18 F FB RNG d s m sv hn hb pe pn pc me mn mc hid -> room18 d0 k d ->
    mem_inv psegsAS m /\ AddrAS.img_hi <= ac_s1 F
    /\ (exists j0 j1 j2 j3 j4 j5 j6 j7 : word,
          rw_cells psegsAS m AddrAS.d_ihdr [C8 j0; C8 j1; C8 j2; C8 j3; C4 j4; C4 j5; C4 j6; C4 j7])
    /\ rng RNG AddrAS.d_ihdr 48 /\ rng RNG (ac_s1 F + 72) 16
    /\ rw_cells psegsAS m (ac_s1 F + 72) [C8 (wz pn)] /\ rw_cells psegsAS m (ac_s1 F + 80) [C8 (wz pe)]
    /\ forall m' : mem,
         rw_cells psegsAS m' AddrAS.d_ihdr
           [C8 (wz hb); C8 (wz pe); C8 (wz pn); C8 (wz pc); C4 (wz me); C4 (wz mn); C4 (wz mc); C4 (wz 0)] ->
         munch [(AddrAS.d_ihdr, AddrAS.d_ihdr + 48)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
         exists dI : DS,
           (forall s0 : PStateA, mIH18 hid d s0 = mret (DSL_OK, dI) s0)
           /\ exists hw' : word,
                st18 F FB RNG dI s m' sv hw'
                /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
                /\ room18 d0 k dI.
  Hypothesis XKKEEP18 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC18 : forall m : mem, exit_kitA m -> LOCALE_OK_SA m.
  Lemma implMDA_bindD18 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run18 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix18 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma implMDA_run_bind18 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) (r : A * DS) s Q ms,
    (forall s0, ma d s0 = mret r s0) ->
    implMDA RNG (f (fst r) (snd r)) s Q ms -> implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d r s Q ms RUN H.
    eapply (implMDA_bindD18 RNG ma f d s (fun r' s' RNG' ms' => r' = r /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply (implMDA_run18 RNG ma (fun _ : DS => r) d s); [exact RUN|].
      apply evtF_doneA. repeat split.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.
  Lemma presFA_trans18 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.
  Lemma s1_num18 : forall F FB sv, ctx18 F FB sv -> 0 <= ac_s1 F /\ ac_s1 F + 224 <= 2^64 /\ ac_s1 F mod 8 = 0.
  Proof.
    intros F FB sv (AOK & ESP & _). destruct AOK as (A32 & ALO & ARS & ASP & AAB & _).
    assert (AT : 0 <= ATOP).
    { pose proof ATOP_range as (R & _). assert (M0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia. }
    unfold ARM_STACK_A, SA_DS_FRAME in *.
    first [ split; [lia|]; split; [lia|]; clear - A32 ESP; Z.div_mod_to_equations; lia | dbgP "S1NUM18"; fail 1 ].
  Qed.
  Lemma post18 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (hw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st18 F FB RNGx dx sx mx sv hw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room18 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 18%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx.
    intros FK (c & w72 & w80 & FPx & MCx & ((lo & mid & DFx) & _) & DKx & _) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame18 k d dx MFx K).
  Qed.
  Ltac dret18 RT FRn :=
    destruct RT as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FRn & ->).
  Theorem SA_A18_core :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 18%N.
  Proof.
    unfold arm_stmtSAx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 18%N d) with (zstepS 18%N d).
    rewrite Z18S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header.
    rewrite <- sa18_entry_arm.
    assert (CTX : ctx18 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (s1_num18 F FB sv CTX) as (S0 & SBB & S8).
    assert (SB : ac_s1 F + 120 <= 2^64) by lia.
    pose proof KROOM18 as (KW0 & KN0 & KWN).
    destruct (OUT18 F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & MEMI & N0 & RH & ST1).
    assert (RM0 : room18 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    apply implMDA_prefix18. unfold arm_regsSA.
    eapply (sa18_s0 _ RNG (ac_s1 F) w0 m FR fc); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply evtF_doneA.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
    pose proof S1 as (c1 & w72a & w80a & _ & _ & _ & _ & _ & GS1).
    pose proof (XKKEEP18 (arm_ctxA F FB) (winArmSA F FB) m m1 XK PR01 GS1) as LOC1.
    eapply implMDA_bindD18.
    { eapply (WINF18 F FB RNG d s m1 sv); [exact CTX| exact S1| exact RM0| exact LOC1| exact FRM]. }
    cbv beta. intros w d2 ps2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wi_post18 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & w72b & w80b & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    dret18 RT2 FR2.
    pose proof (presFA_trans18 _ _ _ _ _ PR01 PR2) as PR02.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    apply implMDA_prefix18. unfold arm_regsSA.
    eapply (sa18_s1 _ RNG2 pv m2 FR2 fc2); [exact PVR| |].
    {
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evtF_doneA. cbv beta iota zeta.
      apply (implMDA_run18 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply evtF_doneA.
      eapply (post18 F FB RNG RNG2 d d2 ps2 m m2 sv hw2 _ _ DSL_SKIP kW);
        [exact FK2| exists c2, w72b, w80b; exact S2| exact FRM2| unfold DSL_SKIP; lia| exact PR02| exact RM2| lia]. }
    intros PNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
    apply evtF_doneA. cbv beta iota zeta.
    eapply implMDA_bindD18.
    { eapply (ZAS18 F FB RNG2 d d2 ps2 m2 c2 sv w72b w80b hw2 slot hnv z ist pv kW);
        [exact CTX| exact S2| exact RM2| exact KW0| exact FRM2| exact WRES| reflexivity]. }
    cbv beta. intros ok d3 ps3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold zas_post18 in PO3.
    destruct PO3 as (FK3 & hb & fc3 & m3 & RT3 & FRM3 & PR3 & RM3 & RES3).
    dret18 RT3 FR3.
    pose proof (fpk_trans _ _ _ _ FK2 FK3) as FK03.
    pose proof (presFA_trans18 _ _ _ _ _ PR02 PR3) as PR03.
    destruct ok; cbn [negb]; cbv beta iota.
    2: {
      destruct RES3 as (-> & S3).
      apply implMDA_prefix18. unfold arm_regsSA.
      eapply (sa18_s2 _ RNG3 0 m3 FR3 fc3); [lia| | intros X; exfalso; lia].
      intros _. apply evtF_doneA.
      apply (implMDA_run18 RNG3 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply evtF_doneA.
      eapply (post18 F FB RNG RNG3 d d3 ps3 m m3 sv hw2 _ _ DSL_SKIP kW);
        [exact FK03| exact S3| exact FRM3| unfold DSL_SKIP; lia| exact PR03| exact RM3| lia]. }
    destruct RES3 as (HBR & w80c & G3).
    apply implMDA_prefix18. unfold arm_regsSA.
    eapply (sa18_s2 _ RNG3 hb m3 FR3 fc3); [lia| intros X; exfalso; lia|].
    intros HNZ. apply evtF_doneA.
    eapply implMDA_bindD18.
    { eapply (BND18 F FB RNG3 d d3 ps3 m3 sv w80c slot hnv z ist pv hb [] kW 256%N SA18_RET_U1);
        [exact CTX| exact G3| exact RM3| exact KW0| exact FRM3| left; reflexivity| left; reflexivity]. }
    cbv beta. intros em d4 ps4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold bd_post18 in PO4.
    destruct PO4 as (FK4 & u1v & fc4 & m4 & RT4 & FRM4 & U1R & EM & MI4 & IMG4 & G4 & PR4 & RM4).
    dret18 RT4 FR4.
    change (Z.of_N 256 + 1) with 257 in EM.
    pose proof (fpk_trans _ _ _ _ FK03 FK4) as FK04.
    pose proof (presFA_trans18 _ _ _ _ _ PR03 PR4) as PR04.
    apply implMDA_prefix18. unfold arm_regsSA.
    eapply (sa18_s3 _ RNG4 u1v m4 FR4 fc4); [exact U1R| exact MI4| exact IMG4|].
    intros y11 y12. apply evtF_doneA.
    set (emz := u1v mod 257) in *.
    assert (EMZR : 0 <= emz < 257) by (subst emz; apply Z.mod_pos_bound; lia).
    eapply implMDA_bindD18.
    { eapply (BND18 F FB RNG4 d d4 ps4 m4 sv w80c slot hnv z ist pv hb [] kW 128%N SA18_RET_U2);
        [exact CTX| exact G4| exact RM4| exact KW0| exact FRM4| right; reflexivity| right; left; reflexivity]. }
    cbv beta. intros nm d5 ps5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold bd_post18 in PO5.
    destruct PO5 as (FK5 & u2v & fc5 & m5 & RT5 & FRM5 & U2R & ENM & MI5 & IMG5 & G5 & PR5 & RM5).
    dret18 RT5 FR5.
    change (Z.of_N 128 + 1) with 129 in ENM.
    pose proof (fpk_trans _ _ _ _ FK04 FK5) as FK05.
    pose proof (presFA_trans18 _ _ _ _ _ PR04 PR5) as PR05.
    apply implMDA_prefix18. unfold arm_regsSA.
    eapply (sa18_s4 _ RNG5 u2v m5 FR5 fc5); [exact U2R| exact MI5| exact IMG5|].
    intros z11 z12 k129 HK129. apply evtF_doneA.
    set (nmz := u2v mod 129) in *.
    assert (NMZR : 0 <= nmz < 129) by (subst nmz; apply Z.mod_pos_bound; lia).
    eapply implMDA_bindD18.
    { eapply (BND18 F FB RNG5 d d5 ps5 m5 sv w80c slot hnv z ist pv hb [] kW 128%N SA18_RET_U3);
        [exact CTX| exact G5| exact RM5| exact KW0| exact FRM5| right; reflexivity| right; right; reflexivity]. }
    cbv beta. intros cm d6 ps6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold bd_post18 in PO6.
    destruct PO6 as (FK6 & u3v & fc6 & m6 & RT6 & FRM6 & U3R & ECM & MI6 & IMG6 & G6 & PR6 & RM6).
    dret18 RT6 FR6.
    change (Z.of_N 128 + 1) with 129 in ECM.
    pose proof (fpk_trans _ _ _ _ FK05 FK6) as FK06.
    pose proof (presFA_trans18 _ _ _ _ _ PR05 PR6) as PR06.
    set (cmz := u3v mod 129) in *.
    assert (CMZR : 0 <= cmz < 129) by (subst cmz; apply Z.mod_pos_bound; lia).
    lazymatch goal with
    | |- implMDA _ (bindD _ ?K _) _ ?QQ _ =>
        assert (KE : forall (eok : bool) (pe : Z) (RNGe : footprint) (de : DS) (pse : PStateA) (me : mem) (fce : bv 32)
                       (FRe : bvmap 5 word) (rae e0 e1 e2 e11 e12 e13 e14 e15 e16 e17 e3 e4 e5 e6 : word),
                   fpk (ac_L F) RNG RNGe -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m me -> room18 d kW de -> frm0 fce ->
                   G18 F FB RNGe de pse me sv w80c slot hnv z ist pv hb [(pe, emz)] ->
                   (eok = true -> 0 < pe < 2^64) -> (eok = false -> pe = 0) ->
                   implMDA RNGe (K eok de) pse QQ
                     (MS (arm_regsSA F FB (wz nmz) rae (wz (ac_gp F)) (wz RATP_A) e0 e1 e2 (wz pe) e11 e12 e13 e14 e15 e16
                            e17 (wz hb) (wz pv) (wz emz) (wz u3v) (wz (129 * (u3v / 129))) (wz SHB) e3 e4 e5 e6)
                         FRe (wz SA18_EJ) fce None me (seg_rom psegsAS)))
    end.
    {
      intros eok pe RNGe de pse me fce FRe rae e0 e1 e2 e11 e12 e13 e14 e15 e16 e17 e3 e4 e5 e6
             FKe PRe RMe FRMe Ge EOK1 EOK0.
      cbv beta.
      lazymatch goal with
      | |- implMDA _ (bindD _ ?K2 _) _ ?QQ _ =>
          assert (KN : forall (nok : bool) (pn : Z) (RNGn : footprint) (dn : DS) (psn : PStateA) (mn : mem) (fcn : bv 32)
                         (FRn : bvmap 5 word) (ran n0 n1 n2 n10 n11 n12 n13 n14 n15 n16 n17 n3 n4 n5 n6 : word),
                     fpk (ac_L F) RNG RNGn -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m mn -> room18 d kW dn ->
                     frm0 fcn ->
                     G18 F FB RNGn dn psn mn sv (wz pe) slot hnv z ist pv hb [(pe, emz); (pn, nmz)] ->
                     (nok = true -> 0 < pn < 2^64) -> (nok = false -> pn = 0) ->
                     implMDA RNGn (K2 nok dn) psn QQ
                       (MS (arm_regsSA F FB (wz nmz) ran (wz (ac_gp F)) (wz RATP_A) n0 n1 n2 n10 n11 n12 n13 n14 n15 n16
                              n17 (wz hb) (wz pv) (wz emz) (wz cmz) (wz pn) (wz SHB) n3 n4 n5 n6)
                           FRn (wz SA18_CJ) fcn None mn (seg_rom psegsAS)))
      end.
      {
        intros nok pn RNGn dn psn mn fcn FRn ran n0 n1 n2 n10 n11 n12 n13 n14 n15 n16 n17 n3 n4 n5 n6
               FKn PRn RMn FRMn Gn NOK1 NOK0.
        cbv beta.
        lazymatch goal with
        | |- implMDA _ (bindD _ ?K3 _) _ ?QQ _ =>
            assert (KC : forall (cok : bool) (pc : Z) (RNGc : footprint) (dc : DS) (psc : PStateA) (mc : mem)
                           (fcc : bv 32) (FRc : bvmap 5 word)
                           (rac q0 q1 q2 q10 q11 q12 q13 q15 q16 q17 q3 q4 q5 q6 : word),
                       fpk (ac_L F) RNG RNGc -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m mc -> room18 d kW dc ->
                       frm0 fcc ->
                       G18 F FB RNGc dc psc mc sv (wz pe) slot hnv z ist pv hb [(pe, emz); (pn, nmz); (pc, cmz)] ->
                       (cok = true -> 0 < pc < 2^64) -> (cok = false -> pc = 0) ->
                       implMDA RNGc (K3 cok dc) psc QQ
                         (MS (arm_regsSA F FB (wz nmz) rac (wz (ac_gp F)) (wz RATP_A) q0 q1 q2 q10 q11 q12 q13 (wz pc) q15
                                q16 q17 (wz hb) (wz pv) (wz emz) (wz cmz) (wz pn) (wz SHB) q3 q4 q5 q6)
                             FRc (wz SA18_HJ) fcc None mc (seg_rom psegsAS)))
        end.
        {
          intros cok pc RNGc dc psc mc fcc FRc rac q0 q1 q2 q10 q11 q12 q13 q15 q16 q17 q3 q4 q5 q6
                 FKc PRc RMc FRMc Gc COK1 COK0.
          cbv beta zeta.
          pose proof (buf_range18 eok pe EOK1 EOK0) as PER.
          pose proof (buf_range18 nok pn NOK1 NOK0) as PNR.
          pose proof (buf_range18 cok pc COK1 COK0) as PCR.
          pose proof (max_eq18 eok pe em emz EM EOK1 EOK0) as MXE.
          pose proof (max_eq18 nok pn nm nmz ENM NOK1 NOK0) as MXN.
          pose proof (max_eq18 cok pc cm cmz ECM COK1 COK0) as MXC.
          first [ rewrite MXE, MXN, MXC | dbgP "T18MX"; fail 1 ].
          set (mxe := max18A pe emz) in *. set (mxn := max18A pn nmz) in *. set (mxc := max18A pc cmz) in *.
          assert (MER : 0 <= mxe < 2^31) by (subst mxe; apply max18A_range; lia).
          assert (MNR : 0 <= mxn < 2^31) by (subst mxn; apply max18A_range; lia).
          assert (MCR : 0 <= mxc < 2^31) by (subst mxc; apply max18A_range; lia).
          first [ lazymatch goal with
                  | |- implMDA _ (bindD (mdl_hd_new ?h) _ _) _ _ _ => set (hh := h) in *
                  end
                | dbgP "T18HH"; fail 1 ].
          destruct (HDR18 F FB RNGc dc psc mc sv slot hnv z ist pv hb pe pn pc emz nmz cmz CTX Gc)
            as (H0 & HB & H8 & MIc & SZc & HS0 & HS1 & D1 & D2 & D3
                & (j24 & j36 & j40 & j48 & j56 & j64 & w72 & C24 & C36 & C40 & C48 & C56 & C64 & CS72 & CS80)
                & RHc & RHSc & RSc & FINH).
          apply implMDA_prefix18. unfold arm_regsSA.
          eapply (sa18_s11 _ RNGc (ac_s1 F) hb pe pn pc emz nmz cmz j24 j36 j40 j48 j56 j64 w72 mc FRc fcc);
            [exact S0| exact SB| exact S8| exact H0| exact HB| exact H8| exact MIc| exact PER| exact PNR| exact PCR
            | lia| lia| lia| exact SZc| exact HS0| exact HS1| exact D1| exact D2| exact D3
            | exact C24| exact C36| exact C40| exact C48| exact C56| exact C64| exact CS72| exact CS80
            | exact RHc| exact RHSc| exact RSc|].
          intros mh MUh WMh MIh N24 N36 N40 N48 N56 N64 N72 N80.
          destruct (FINH mh MUh WMh MIh N24 N36 N40 N48 N56 N64 N72 N80) as [Hc PRh].
          pose proof (presFA_trans18 _ _ _ _ _ PRc PRh) as PRch.
          eapply (IGH18 _ F FB RNGc d dc psc mh sv slot hnv z ist pv hb pe pn pc mxe mxn mxc kW em nm cm eok nok cok hh);
            [exact CTX| exact Hc| exact RMc| exact KW0| exact FRMc| reflexivity
            | symmetry; exact MXE| symmetry; exact MXN| symmetry; exact MXC
            | exact EOK1| exact EOK0| exact NOK1| exact NOK0| exact COK1| exact COK0|].
          intros ms9 PO9. apply evtF_doneA. unfold igh_post18 in PO9.
          destruct PO9 as (rcv & fc9 & m9 & hid & d91 & d92 & d93 & dF & ist' & h' & RT9 & FRM9 & RCR & E1 & E2 & E3 & E4
                           & E5 & MI9 & C112 & R112 & HNR & N9 & PR9 & RM9).
          dret18 RT9 FR9.
          pose proof (presFA_trans18 _ _ _ _ _ PRch PR9) as PRc9.
          first [ eapply (implMDA_run_bind18 RNGc _ _ dc (hid, d91)); [exact E1|] | dbgP "T18E1"; fail 1 ].
          cbn [fst snd]. cbv beta.
          first [ eapply (implMDA_run_bind18 RNGc _ _ d91 (tt, d92)); [exact E2|] | dbgP "T18E2"; fail 1 ].
          cbn [fst snd]. cbv beta.
          first [ rewrite E3 | dbgP "T18E3"; fail 1 ].
          cbv beta iota.
          first [ eapply (implMDA_run_bind18 RNGc _ _ d92 (tt, d93)); [exact E4|] | dbgP "T18E4"; fail 1 ].
          cbn [fst snd]. cbv beta.
          first [ eapply (implMDA_run_bind18 RNGc _ _ d93 (tt, dF)); [exact E5|] | dbgP "T18E5"; fail 1 ].
          cbn [fst snd]. cbv beta.
          apply implMDA_prefix18. unfold arm_regsSA.
          eapply (sa18_s12 _ RNGc (ac_s1 F) hnv mxe mxn mxc (wz rcv) m9 FR9 fc9);
            [exact S0| exact SB| exact S8| exact MI9| exact HNR| exact MER| exact MNR| exact MCR| exact C112| exact R112|].
          apply evtF_doneA.
          eapply implMDA_bindD18.
          { first [ eapply (NOTE18 F FB RNGc d dF psc m9 sv hnv hb pe pn pc mxe mxn mxc hid kW rcv);
                      [exact CTX| exact N9| exact RM9| exact KW0| exact KWN| exact RCR| exact FRM9]
                  | dbgP "T18NOTE"; fail 1 ]. }
          cbv beta. intros [] d10 ps10 RNG10 ms10 PO10. cbn [fst snd] in PO10. unfold nt_post18 in PO10.
          destruct PO10 as (FK10 & y0 & fc10 & m10 & RT10 & FRM10 & N10 & (hw10 & S10) & PR10 & RM10).
          dret18 RT10 FR10.
          pose proof (fpk_trans _ _ _ _ FKc FK10) as FKx.
          pose proof (presFA_trans18 _ _ _ _ _ PRc9 PR10) as PRx.
          destruct (IHDR18 F FB RNG10 d d10 ps10 m10 sv hnv hb pe pn pc mxe mxn mxc hid (kW + kN) CTX N10 RM10)
            as (MI10 & IMG10 & (j0 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & IH10) & RI10 & RF10 & C72 & C80 & FINI).
          destruct (Z.eq_dec rcv Z_OK) as [RZ|RNZ].
          -
            subst rcv. rewrite Z.eqb_refl. cbv beta iota.
            apply implMDA_prefix18. unfold arm_regsSA.
            eapply (sa18_s13 _ RNG10 (ac_s1 F) Z_OK j0 j1 j2 j3 j4 j5 j6 j7 (wz pn) (wz pe) m10 FR10 fc10);
              [exact RCR| exact S0| exact SB| exact S8| exact IMG10| exact MI10| exact IH10| exact RI10| exact RF10| exact C72
              | exact C80| intros X; exfalso; apply X; reflexivity|].
            intros _ m11 v10 v11 IH11 MU11 WM11 MI11. apply evtF_doneA.
            destruct (FINI m11 IH11 MU11 WM11 MI11) as (dI & RUNI & hw11 & S11 & PR11 & RM11).
            first [ apply (implMDA_run18 RNG10 _ (fun _ : DS => (DSL_OK, dI))); [exact RUNI|] | dbgP "T18RUNI"; fail 1 ].
            apply evtF_doneA.
            first [ eapply (post18 F FB RNG RNG10 d dI ps10 m m11 sv hw11 _ _ DSL_OK (kW + kN));
                      [exact FKx| exact S11| exact FRM10| unfold DSL_OK; lia
                      | exact (presFA_trans18 _ _ _ _ _ PRx PR11)| exact RM11| lia]
                  | dbgP "T18POSTOK"; fail 1 ].
          -
            rewrite (proj2 (Z.eqb_neq rcv Z_OK) RNZ). cbv beta iota.
            apply (implMDA_run18 RNG10 _ (fun d0 : DS => (DSL_LIBERR, d0))); [intros s0; reflexivity|].
            unfold arm_regsSA.
            eapply (sa18_s13 _ RNG10 (ac_s1 F) rcv j0 j1 j2 j3 j4 j5 j6 j7 (wz pn) (wz pe) m10 FR10 fc10);
              [exact RCR| exact S0| exact SB| exact S8| exact IMG10| exact MI10| exact IH10| exact RI10| exact RF10| exact C72
              | exact C80| | intros X; exfalso; exact (RNZ X)].
            intros _. apply evtF_doneA.
            first [ eapply (post18 F FB RNG RNG10 d d10 ps10 m m10 sv hw10 _ _ DSL_LIBERR (kW + kN));
                      [exact FKx| exact S10| exact FRM10| unfold DSL_LIBERR; lia| exact PRx| exact RM10| lia]
                  | dbgP "T18POSTERR"; fail 1 ].
        }
        apply implMDA_prefix18. unfold arm_regsSA.
        eapply (sa18_s9 _ RNGn cmz mn FRn fcn); [lia| |].
        - intros CZ0. apply evtF_doneA.
          replace (cm =? 0)%N with true by (symmetry; apply N.eqb_eq; lia). cbv iota.
          eapply (implMDA_run_bind18 RNGn _ _ dn (false, dn)); [intros s0; reflexivity|]. cbn [fst snd]. cbv beta.
          eapply (KC false 0 RNGn dn psn mn fcn FRn);
            [exact FKn| exact PRn| exact RMn| exact FRMn
            | rewrite CZ0; exact (XNIL18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gn)
            | intros X; discriminate X| intros _; reflexivity].
        - intros CNZ. apply evtF_doneA.
          replace (cm =? 0)%N with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
          eapply implMDA_bindD18.
          { eapply (ZAB18 F FB RNGn d dn psn mn sv (wz pe) slot hnv z ist pv hb [(pe, emz); (pn, nmz)] kW cm cmz
                      SA18_RET_ZC);
              [exact CTX| exact Gn| exact RMn| exact KW0| exact FRMn| exact ECM| lia| right; right; reflexivity]. }
          cbv beta. intros cok d8 ps8 RNG8 ms8 PO8. cbn [fst snd] in PO8. unfold zab_post18 in PO8.
          destruct PO8 as (FK8 & pc & fc8 & m8 & RT8 & FRM8 & COK & G8 & PR8 & RM8).
          dret18 RT8 FR8.
          apply implMDA_prefix18. unfold arm_regsSA.
          eapply (sa18_s10 _ RNG8 m8 FR8 fc8). apply evtF_doneA.
          eapply (KC cok pc RNG8 d8 ps8 m8 fc8 FR8);
            [exact (fpk_trans _ _ _ _ FKn FK8)| exact (presFA_trans18 _ _ _ _ _ PRn PR8)| exact RM8| exact FRM8
            | exact G8
            | destruct cok; [intros _; exact COK| intros X; discriminate X]
            | destruct cok; [intros X; discriminate X| intros _; exact COK]].
      }
      destruct (E80_18 F FB RNGe de pse me sv w80c slot hnv z ist pv hb [(pe, emz)] CTX Ge) as (MIe & C80e & R80e & ST80).
      apply implMDA_prefix18. unfold arm_regsSA.
      eapply (sa18_s7 _ RNGe (ac_s1 F) nmz u3v (wz pe) w80c me FRe fce);
        [exact S0| exact SB| exact S8| exact MIe| exact C80e| exact R80e| exact U3R| lia| |].
      - intros NZ0 m7 MU7 WM7 MI7 C7. apply evtF_doneA.
        destruct (ST80 m7 (wz pe) MU7 WM7 MI7 C7) as [G7 PR7].
        replace (nm =? 0)%N with true by (symmetry; apply N.eqb_eq; lia). cbv iota.
        eapply (implMDA_run_bind18 RNGe _ _ de (false, de)); [intros s0; reflexivity|]. cbn [fst snd]. cbv beta.
        eapply (KN false 0 RNGe de pse m7 fce FRe);
          [exact FKe| exact (presFA_trans18 _ _ _ _ _ PRe PR7)| exact RMe| exact FRMe
          | rewrite NZ0; exact (XNIL18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G7)
          | intros X; discriminate X| intros _; reflexivity].
      - intros NNZ m7 MU7 WM7 MI7 C7. apply evtF_doneA.
        destruct (ST80 m7 (wz pe) MU7 WM7 MI7 C7) as [G7 PR7].
        replace (nm =? 0)%N with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
        eapply implMDA_bindD18.
        { eapply (ZAB18 F FB RNGe d de pse m7 sv (wz pe) slot hnv z ist pv hb [(pe, emz)] kW nm nmz SA18_RET_ZN);
            [exact CTX| exact G7| exact RMe| exact KW0| exact FRMe| exact ENM| lia| right; left; reflexivity]. }
        cbv beta. intros nok d8 ps8 RNG8 ms8 PO8. cbn [fst snd] in PO8. unfold zab_post18 in PO8.
        destruct PO8 as (FK8 & pn & fc8 & m8 & RT8 & FRM8 & NOK & G8 & PR8 & RM8).
        dret18 RT8 FR8.
        apply implMDA_prefix18. unfold arm_regsSA.
        eapply (sa18_s8 _ RNG8 m8 FR8 fc8). apply evtF_doneA.
        eapply (KN nok pn RNG8 d8 ps8 m8 fc8 FR8);
          [exact (fpk_trans _ _ _ _ FKe FK8)
          | exact (presFA_trans18 _ _ _ _ _ (presFA_trans18 _ _ _ _ _ PRe PR7) PR8)| exact RM8| exact FRM8
          | exact G8
          | destruct nok; [intros _; exact NOK| intros X; discriminate X]
          | destruct nok; [intros X; discriminate X| intros _; exact NOK]].
    }
    apply implMDA_prefix18. unfold arm_regsSA.
    eapply (sa18_s5 _ RNG6 u3v emz k129 m6 FR6 fc6); [exact U3R| lia| exact HK129| |].
    - intros EZ0. apply evtF_doneA.
      replace (em =? 0)%N with true by (symmetry; apply N.eqb_eq; lia). cbv iota.
      eapply (implMDA_run_bind18 RNG6 _ _ d6 (false, d6)); [intros s0; reflexivity|]. cbn [fst snd]. cbv beta.
      eapply (KE false 0 RNG6 d6 ps6 m6 fc6 FR6);
        [exact FK06| exact PR06| exact RM6| exact FRM6
        | rewrite EZ0; exact (XNIL18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G6)
        | intros X; discriminate X| intros _; reflexivity].
    - intros ENZ. apply evtF_doneA.
      replace (em =? 0)%N with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
      eapply implMDA_bindD18.
      { eapply (ZAB18 F FB RNG6 d d6 ps6 m6 sv w80c slot hnv z ist pv hb [] kW em emz SA18_RET_ZE);
          [exact CTX| exact G6| exact RM6| exact KW0| exact FRM6| exact EM| lia| left; reflexivity]. }
      cbv beta. intros eok d7 ps7 RNG7 ms7 PO7. cbn [fst snd] in PO7. unfold zab_post18 in PO7.
      destruct PO7 as (FK7 & pe & fc7 & m7 & RT7 & FRM7 & EOK & G7 & PR7 & RM7).
      dret18 RT7 FR7.
      apply implMDA_prefix18. unfold arm_regsSA.
      eapply (sa18_s6 _ RNG7 m7 FR7 fc7). apply evtF_doneA.
      eapply (KE eok pe RNG7 d7 ps7 m7 fc7 FR7);
        [exact (fpk_trans _ _ _ _ FK06 FK7)| exact (presFA_trans18 _ _ _ _ _ PR06 PR7)| exact RM7| exact FRM7
        | exact G7
        | destruct eok; [intros _; exact EOK| intros X; discriminate X]
        | destruct eok; [intros X; discriminate X| intros _; exact EOK]].
  Qed.
  Theorem SA_A18_proof :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg.SA_A18.SA_A18_stmt RESV zstepS zkill_def zkill_inf zkill_gz zser_def
      zser_inf zser_gz zser_fd librep hp AI exit_kitA.
  Proof. exact SA_A18_core. Qed.
End Arm18SA.
