(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderReadWalkAU HeaderAllocWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit.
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
#[local] Abbreviation evtFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation evtF_doneA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation fpk_trans := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation infh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh.
#[local] Abbreviation mdl_hd_new := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_new.
#[local] Abbreviation mdl_ib_put := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_put.
#[local] Abbreviation mdl_hd_put := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put.
#[local] Abbreviation mdl_hstore := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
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
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition frame18 (F : actxA) (FB : Z) (sv : list word) (w72 w80 hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m)
    /\ rw_cells psegsAUS m (ac_s1 F + 72) [C8 w72] /\ rw_cells psegsAUS m (ac_s1 F + 80) [C8 w80]
    /\ rw_cells psegsAUS m (ac_s1 F + 112) [C8 hw].
  Definition st18c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (w72 w80 hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame18 F FB sv w72 w80 hw m /\ dfkA FB m
    /\ mem_inv psegsAUS m /\ glob_shzSAU m.
  Definition st18 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists (c : vmc) (w72 w80 : word), st18c F FB RNG d s m c sv w72 w80 hw.
  Definition room18 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret18 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).
  Definition src18 (d : DS) (c : vmc) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hn /\ (slot < 16)%N /\ 0 <= hn < 2^64
    /\ DslBytes.nthN slot (d_h d) h_empty
       = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
    /\ DslBytes.nthN slot (pws c) 0 = pv.
  Definition wi_post18 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option infh) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc) (w72 w80 : word),
         ret18 F FB (wz 2) want_ret (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st18c F FB RNG' d' s' m' c' sv w72 w80 hw
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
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
         ret18 F FB (wz 2) alloc_ret (wz hb) s6 (wz pv) s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room18 d0 k d'
         /\ if ok then 0 < hb < 2^64 /\ exists w80 : word, G18 F FB RNG' d' s' m' sv w80 slot hn z st pv hb []
            else hb = 0 /\ st18 F FB RNG' d' s' m' sv hw.
  Definition bd_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word) (w80 : word)
      (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)) (cap : N) (RET : Z)
      (rcw s6 s7 s8 s9 s11 : word)
      (r : N) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (u : Z) (fc' : bv 32) (m' : mem),
         ret18 F FB rcw RET (wz u) s6 s7 s8 s9 (wz SHB) s11 fc' m' ms'
         /\ frm0 fc' /\ 0 <= u <= Z.of_N cap /\ Z.of_N r = u
         /\ mem_inv psegsAUS m' /\ rng RNG' AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
         /\ G18 F FB RNG' d' s' m' sv w80 slot hn z st pv hb bl
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room18 d0 k d'.
  Definition zab_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word) (w80 : word)
      (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)) (nz : Z) (RET : Z)
      (rcw s6 s7 s8 s9 s11 : word)
      (ok : bool) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (q : Z) (fc' : bv 32) (m' : mem),
         ret18 F FB rcw RET (wz q) s6 s7 s8 s9 (wz SHB) s11 fc' m' ms'
         /\ frm0 fc'
         /\ (if ok then 0 < q < 2^64 else q = 0)
         /\ G18 F FB RNG' d' s' m' sv w80 slot hn z st pv hb (bl ++ [(q, nz)])
         /\ rw_cells psegsAUS m' (ac_s1 F+88) [C8 (wz (V_A F))]
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room18 d0 k d'.
  Definition igh_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (d : DS) (s : PStateA) (m : mem)
      (sv : list word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (hb pe pn pc me mn mc : Z) (h : gz_header)
      (rcw : word) (ms' : machine_state) : Prop :=
    exists (rcv : Z) (fc' : bv 32) (m' : mem) (hid : Z) (d1 d2 d3 dF : DS) (st' : inflate_state) (h' : gz_header),
      ret18 F FB rcw header_ret (wz rcv) (wz hb) (wz pc) (wz me) (wz mc) (wz SHB) (wz mn) fc' m' ms'
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ (forall s0 : PStateA, mdl_hd_new h d s0 = mret (hid, d1) s0)
      /\ (forall s0 : PStateA,
            mdl_ib_put hid {| ib_extra := gzh_extra h; ib_name := gzh_name h; ib_comm := gzh_comment h |} d1 s0
            = mret (tt, d2) s0)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflateGetHeader_m st hid h = (st', rcv, h')
      /\ (forall s0 : PStateA, mdl_hd_put hid h' d2 s0 = mret (tt, d3) s0)
      /\ (forall s0 : PStateA,
            mdl_hstore slot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF (ZO_inf z st') hn d3 s0 = mret (tt, dF) s0)
      /\ mem_inv psegsAUS m' /\ rw_cells psegsAUS m' (ac_s1 F + 112) [C8 (wz hn)] /\ rng RNG (ac_s1 F + 112) 8
      /\ 0 <= hn < 2^64 /\ rw_cells psegsAUS m' (ac_s1 F+88) [C8 (wz (V_A F))] /\ rng RNG (ac_s1 F+88) 8
      /\ N18 F FB RNG dF s m' sv hn hb pe pn pc me mn mc hid
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
      /\ room18 d0 k dF.
  Definition nt_post18 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word)
      (hn hb pe pn pc me mn mc hid rcv : Z)
      (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret18 F FB (wz rcv) note_ret a0 (wz hb) (wz pc) (wz me) (wz mc) (wz SHB) (wz mn) fc' m' ms'
         /\ frm0 fc'
         /\ N18 F FB RNG' d' s' m' sv hn hb pe pn pc me mn mc hid
         /\ (exists hw' : word, st18 F FB RNG' d' s' m' sv hw')
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room18 d0 (k + kN) d'.
  Lemma implMDA_bindD18 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run18 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtFA psegsAUS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix18 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtFA psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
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
    unfold ARM_STACK_A, SAU_DS_FRAME in *.
    split; [lia|]; split; [lia|]; clear - A32 ESP; Z.div_mod_to_equations; lia.
  Qed.
  Lemma post18 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (hw gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st18 F FB RNGx dx sx mx sv hw -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> room18 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSAU librep hp AI F FB 18%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSAU F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SAU_DEPI) fcx None mx (seg_rom psegsAUS)).
  Proof.
    intros until fcx.
    intros FK (c & w72 & w80 & FPx & MCx & ((lo & mid & DFx) & _) & DKx & _) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSAU.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame18 k d dx MFx K).
  Qed.
End Arm18SA.
