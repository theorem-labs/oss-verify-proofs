(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzqS ZHooksS GzErrorS StrError
     GzReadM GzReadFuel GzGetsM GzRdSFuel.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A43_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation errnv g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gz_errnum g).
#[local] Abbreviation eofv g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gzeof_m g).
#[local] Abbreviation nulv out := (match out with None => 1 | Some _ => 0 end).
#[local] Abbreviation slen l := (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateApi2.zstrlen l)).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma mf_arm_frame43 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.

 
Definition hs43 (d : DS) (slot : N) (g : gzst) (n : Z) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := n |}).

Lemma mf_hs43 : forall k (d0 d : DS) slot g n, mfSA k d0 d -> mfSA k d0 (hs43 d slot g n).
Proof. intros k d0 d slot g n M. unfold hs43. destruct M; constructor; simpl; auto. Qed.

Lemma scio43 : 0 < SA43_SCIO < 2^64.
Proof. unfold SA43_SCIO. split; apply Z.ltb_lt; vm_compute; reflexivity. Qed.

Section Arm43SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
   
  Variable PG43 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variable LN43 : mem -> option (list Z) -> Prop.

  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

   
  Definition mHG43 := DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptrA) (T:=zt) (H:=zobj)
                        Lz K_GZ.
  Definition mBD43 := DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptrA) (T:=zt) (H:=zobj)
                        Lz SC_IO.
  Definition mGG43 (len : Z) (g : gzst) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS dmA dfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGetsM.gzgets_m
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m
                   (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzErrorS.gz_error_h)
                   (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadFuel.rd_look
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m)
                   (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadFuel.rd_decomp
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.GZ_RD_FUEL)
                   hk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRdSFuel.GZ_RD_SFUEL g)
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.GZ_RD_FUEL len g).
  Definition mNT43 (len nul err eof : Z) : MDA unit :=
    znote psa_so set_so_psa (DslBytes.s "gz_gets len="%string ++ udecZ len ++ DslBytes.s " null="%string ++ sdecZ nul
                             ++ DslBytes.s " err="%string ++ sdecZ err ++ DslBytes.s " eof="%string ++ sdecZ eof ++ [10]).
  Definition mRP43 (l : list Z) : MDA unit :=
    zreport psa_so set_so_psa (DslBytes.s "  line"%string) 0
      (firstn (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateApi2.zstrlen l) l).

   
  Definition ctx43 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition st43c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition st43 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) : Prop :=
    exists c : vmc, st43c F FB RNG d s m c sv.
  Definition room43 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret43 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
   
  Definition hslot43 (d : DS) (c : vmc) (slot : N) (e : handle zobj) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N /\ nthN slot (d_h d) h_empty = e
    /\ (exists g, h_p e = Some (ZO_gz g)) /\ nthN slot (pws c) 0 = pv.
   
  Definition gzslot43 (d : DS) (c : vmc) (slot : N) (g : gzst) (pv : Z) : Prop :=
    0 < pv < 2^64 /\ (slot < 16)%N
    /\ h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) /\ nthN slot (pws c) 0 = pv.
  Definition hfound43 (d : DS) (c : vmc) (w : option (N * handle zobj)) (pv : Z) : Prop :=
    match w with None => pv = 0 | Some (slot, e) => hslot43 d c slot e pv end.

   
  Definition hg_post43 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (s6 s7 s8 s9 s10 s11 : word) (w : option (N * handle zobj)) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret43 F FB (wz 2) SA43_RET_HGET (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st43c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room43 d0 0 d' /\ hfound43 d' c' w pv.
  Definition bd_post43 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (w : option (N * handle zobj)) (pv : Z) (s7 s8 s9 s10 s11 : word) (b : N) (d' : DS) (s' : PStateA)
      (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (u : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret43 F FB (wz 2) SA43_RET_U16 (wz u) (wz pv) s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st43c F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room43 d0 0 d' /\ 0 <= u < 65536 /\ Z.of_N b = u mod SA43_BND /\ hfound43 d' c' w pv.
  Definition gg_post43 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (slot : N) (n pv len : Z) (s9 s10 s11 : word) (res : option (list Z) * gzst) (d' : DS) (s' : PStateA)
      (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (q kg : Z) (fc' : bv 32) (m' : mem),
         ret43 F FB (wz 2) SA43_RET_GETS (wz q) (wz pv) (wz (FB + 208)) (wz len) s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ 0 <= kg <= 60 /\ room43 d0 kg d'
         /\ PG43 F FB RNG' d' s' m' sv slot n (snd res) pv /\ LN43 m' (fst res)
         /\ q = match fst res with None => 0 | Some _ => SA43_SCIO end.
  Definition nt_post43 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (out : option (list Z)) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret43 F FB rcw SA43_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st43 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room43 d0 (k + 1) d' /\ LN43 m' out.
  Definition rp_post43 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (k : Z) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret43 F FB rcw SA43_RET_REP a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st43 F FB RNG' d' s' m' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room43 d0 (k + 1) d'.

   
  Hypothesis Z43S : zstepS 43%N
    = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsArmS.op_gz_gets PStateA aptrA dmA dfA psa_so set_so_psa.

   
  Hypothesis HG43 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx43 F FB sv -> st43 F FB RNG d s m sv -> room43 d 0 d -> frm0 fc ->
    implMDA RNG (mHG43 d) s
      (fun r s' RNG' ms' => hg_post43 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA43_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5) (wz 0)
             a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)).

   
  Hypothesis BD43 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (w : option (N * handle zobj)) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx43 F FB sv -> st43c F FB RNG d s m c sv -> room43 d0 0 d -> frm0 fc -> hfound43 d c w pv ->
    implMDA RNG (mBD43 d) s
      (fun r s' RNG' ms' => bd_post43 F FB RNG d0 m sv w pv s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA43_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).

   
  Hypothesis GG43 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (e : handle zobj) (g : gzst) (pv len : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx43 F FB sv -> st43c F FB RNG d s m c sv -> room43 d0 0 d -> frm0 fc -> hslot43 d c slot e pv ->
    h_p e = Some (ZO_gz g) -> 0 <= len <= 32768 ->
    implMDA RNG (mGG43 len g d) s
      (fun r s' RNG' ms' => gg_post43 F FB RNG d0 m sv slot (h_n e) pv len s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA43_RET_GETS) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz SA43_SCIO) (wz len)
             a3 a4 a5 a6 a7 (wz pv) (wz (FB + 208)) (wz len) s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_gzgets) fc None m (seg_rom psegsAS)).

   
  Hypothesis HS43 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (n : Z) (g : gzst) (pv : Z),
    PG43 F FB RNG d s m sv slot n g pv ->
    exists c : vmc, st43c F FB RNG (hs43 d slot g n) s m c sv /\ gzslot43 (hs43 d slot g n) c slot g pv
                    /\ dinv (hs43 d slot g n).

  

  Hypothesis QB43 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (g : gzst) (pv len : Z) (out : option (list Z)) (q : Z) (Q : machine_state -> Prop)
      (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx43 F FB sv -> st43c F FB RNG d s m c sv -> gzslot43 d c slot g pv -> LN43 m out ->
    q = match out with None => 0 | Some _ => SA43_SCIO end -> 0 <= len <= 32768 ->
    (forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
       st43c F FB RNG d s m' c sv -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' -> LN43 m' out ->
       -2^31 <= errnv g < 2^31 -> -2^31 <= eofv g < 2^31 ->
       evtF psegsAS RNG Q
         (MS (arm_regsSA F FB (wz q) (wz SA43_RET_EOF) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7
                (wz (eofv g)) y11 y12 y13 y14 y15 y16 y17
                (wz pv) (wz (errnv g)) (wz len) (wz (nulv out)) s10 s11 y28 y29 y30 y31)
             FR (wz SA43_RET_EOF) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz q) a1 a2 a3 a4 a5 a6 a7
             (wz pv) (wz (FB + 208)) (wz len) s9 s10 s11 t3 t4 t5 t6)
          FR (wz SA43_RET_GETS) fc None m (seg_rom psegsAS)).

   
  Hypothesis NT43 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (k len nul err eof q pv : Z) (out : option (list Z))
      (t0 t1 t2 a6 a7 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx43 F FB sv -> st43 F FB RNG d s m sv -> room43 d0 k d -> 0 <= k <= 60 -> 0 <= len <= 32768 ->
    (nul = 0 \/ nul = 1) -> -2^31 <= err < 2^31 -> -2^31 <= eof < 2^31 -> LN43 m out -> frm0 fc ->
    implMDA RNG (mNT43 len nul err eof d) s
      (fun r s' RNG' ms' => nt_post43 F FB RNG d0 k m sv (wz q) (wz pv) (wz err) (wz len) (wz nul) s10 s11 out
                              (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz q) (wz SA43_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA43_FMT)
             (wz len) (wz nul) (wz err) (wz eof) a6 a7 (wz pv) (wz err) (wz len) (wz nul) s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

   
  Hypothesis SL43 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (l : list Z) (q : Z) (Q : machine_state -> Prop)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx43 F FB sv -> st43c F FB RNG d s m c sv -> LN43 m (Some l) -> q = SA43_SCIO ->
    (forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
       st43c F FB RNG d s m' c sv -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' -> LN43 m' (Some l) ->
       evtF psegsAS RNG Q
         (MS (arm_regsSA F FB (wz q) (wz SA43_RET_SL) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7
                (wz (slen l)) y11 y12 y13 y14 y15 y16 y17 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
             FR (wz SA43_RET_SL) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (arm_regsSA F FB (wz q) (wz SA43_RET_SL) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz q) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f___interceptor_trampoline_strlen) fc None m (seg_rom psegsAS)).

   
  Hypothesis RP43 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (k : Z) (l : list Z) (q : Z)
      (t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx43 F FB sv -> st43 F FB RNG d s m sv -> room43 d0 k d -> 0 <= k <= 61 -> LN43 m (Some l) -> q = SA43_SCIO ->
    frm0 fc ->
    implMDA RNG (mRP43 l d) s
      (fun r s' RNG' ms' => rp_post43 F FB RNG d0 k m sv (wz q) s6 s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz q) (wz SA43_RET_REP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA43_LINE) (wz 0)
             (wz q) (wz (slen l)) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS)).

   
  Lemma implMDA_bindD43 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_run43 : forall {A} RNG (f : MDA A) (g : DS -> A * DS) (d : DS) s Q ms,
    (forall s0, f d s0 = mret (g d) s0) ->
    evtF psegsAS RNG (Q (g d) s RNG) ms -> implMDA RNG (f d) s Q ms.
  Proof.
    intros A RNG f g d s Q ms RUN H. unfold implMDA. rewrite RUN.
    fold (implMDA RNG (mret (g d)) s Q ms). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. exact H.
  Qed.
  Lemma implMDA_prefix43 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.
  Lemma presFA_trans43 : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

   
  Lemma fb43_rng : forall FB,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    0 <= FB /\ FB + 208 < 2^64.
  Proof.
    intros FB B.
    assert (FS : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
      by (apply Z.leb_le; vm_compute; reflexivity).
    assert (I0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI)
      by (apply Z.leb_le; vm_compute; reflexivity).
    assert (K0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS < 2^47)
      by (apply Z.ltb_lt; vm_compute; reflexivity).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk in B.
    destruct B as [[B1 B2]|[B1 B2]].
    - split; lia.
    - match type of B1 with ?X <= _ => assert (X0 : 0 <= X) by (apply Z.leb_le; vm_compute; reflexivity) end.
      split; lia.
  Qed.

   
  Lemma post43 : forall (F : actxA) (FB : Z) (RNG RNGx : footprint) (d dx : DS) (sx : PStateA) (m mx : mem) (sv : list word)
      (gp tp : word) (rc0 k : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FRx : bvmap 5 word) (fcx : bv 32),
    fpk (ac_L F) RNG RNGx -> st43 F FB RNGx dx sx mx sv -> frm0 fcx -> 0 <= rc0 <= 2 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> room43 d k dx -> 0 <= k <= 64 ->
    fpk (ac_L F) RNG RNGx
    /\ arm_postSA librep hp AI F FB 43%N d m sv gp tp (rc0, dx) sx RNGx
         (MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FRx (wz SA_DEPI) fcx None mx (seg_rom psegsAS)).
  Proof.
    intros until fcx. intros FK (c & FPx & MCx & (lo & mid & DFx) & DKx) FRMx RC PRx (_ & _ & MFx & _) K.
    split; [exact FK|]. unfold arm_postSA.
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FRx, fcx, mx, lo, mid.
    split; [reflexivity|]. split; [exact FRMx|]. split; [exact RC|]. split; [exists c; exact MCx|].
    split; [exact DFx|]. split; [exact DKx|]. split; [exact PRx|].
    exact (mf_arm_frame43 k d dx MFx K).
  Qed.

   
  Theorem sa43_core : arm_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 43%N.
  Proof.
    unfold arm_stmtSA.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM FS GZR.
     
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    try (replace ((28 <=? 43)%N) with true by reflexivity).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG _ (fun d0 : DS => (d_t d0, d0)));
      [intros s0; reflexivity|].
    cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z43S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsArmS.op_gz_gets.
    rewrite sa43_entry_arm.
    assert (CTX : ctx43 F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (fb43_rng FB BK) as (FB0 & FB1).
    pose proof scio43 as SCR.
    assert (S0 : st43 F FB RNG d s m sv).
    { destruct MI as (c0 & MC0). exists c0. exact (conj FPA (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) DK))). }
    assert (RM0 : room43 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
     
    apply implMDA_prefix43. unfold arm_regsSA.
    eapply (sa43_s0 _ RNG (V_A F) m FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD43.
    { eapply (HG43 F FB RNG d s m sv); [exact CTX| exact S0| exact RM0| exact FRM]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold hg_post43 in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & WF2).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
     
    apply implMDA_prefix43. unfold arm_regsSA.
    eapply (sa43_s1 _ RNG2 (V_A F) (wz pv) m2 FR2 fc2).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD43.
    { eapply (BD43 F FB RNG2 d d2 s2 m2 c2 sv w pv); [exact CTX| exact S2| exact RM2| exact FRM2| exact WF2]. }
    cbv beta. intros b d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold bd_post43 in PO3.
    destruct PO3 as (FK3 & u & fc3 & m3 & c3 & RT3 & FRM3 & S3 & PR3 & RM3 & UR & BE & WF3).
    destruct RT3 as (ra3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK3) as FK03.
    pose proof (presFA_trans43 _ _ _ _ _ PR2 PR3) as PR03.
    assert (PVR : 0 <= pv < 2^64).
    { unfold hfound43 in WF3. destruct w as [[slot e]|]; [destruct WF3 as (X & _); lia| rewrite WF3; lia]. }
     
    apply implMDA_prefix43. unfold arm_regsSA.
    eapply (sa43_s2 _ RNG3 FB pv u m3 FR3 fc3); [exact PVR| exact UR| exact FB0| exact FB1| |].
    -  
      intros PV0. unfold hfound43 in WF3. destruct w as [[slot e]|]; [destruct WF3 as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      apply (implMDA_run43 RNG3 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (post43 F FB RNG RNG3 d d3 s3 m m3 sv _ _ DSL_SKIP 0);
        [exact FK03| exists c3; exact S3| exact FRM3| unfold DSL_SKIP; lia| exact PR03| exact RM3| lia].
    -  
      intros PNZ. unfold hfound43 in WF3. destruct w as [[slot e]|]; [| exfalso; exact (PNZ WF3)].
      pose proof WF3 as (_ & _ & _ & (g & HPE) & _).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
      rewrite HPE. cbv beta iota zeta.
      assert (LR : 0 <= Z.of_N b <= 32768) by (rewrite BE; unfold SA43_BND; pose proof (Z.mod_pos_bound u 32769); lia).
      rewrite <- BE.
      eapply implMDA_bindD43.
      { eapply (GG43 F FB RNG3 d d3 s3 m3 c3 sv slot e g pv (Z.of_N b));
          [exact CTX| exact S3| exact RM3| exact FRM3| exact WF3| exact HPE| exact LR]. }
      cbv beta. intros [out g'] d4 s4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold gg_post43 in PO4.
      destruct PO4 as (FK4 & q & kg & fc4 & m4 & RT4 & FRM4 & PR4 & KG & RM4 & PG4 & LN4 & QE).
      destruct RT4 as (ra4 & g0 & g1 & g2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR4 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FK4) as FK04.
      pose proof (presFA_trans43 _ _ _ _ _ PR03 PR4) as PR04.
      cbv beta iota zeta.
       
      destruct (HS43 F FB RNG4 d4 s4 m4 sv slot (h_n e) g' pv PG4) as (c5 & S5 & GS5 & DI5).
      assert (RM5 : room43 d kg (hs43 d4 slot g' (h_n e))).
      { destruct RM4 as (R1 & R2 & R3 & _). exact (conj R1 (conj R2 (conj (mf_hs43 kg d d4 slot g' (h_n e) R3) DI5))). }
      match goal with |- implMDA _ _ _ _ ?MS0 =>
        eapply (implMDA_bindD43 RNG4 _ _ d4 s4
                  (fun r s' RNG' ms' => r = (tt, hs43 d4 slot g' (h_n e)) /\ s' = s4 /\ RNG' = RNG4 /\ ms' = MS0));
        [ apply (implMDA_run43 RNG4 _ (fun d0 : DS => (tt, hs43 d0 slot g' (h_n e))));
          [ intros s0; reflexivity
          | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done; repeat split ]
        | ] end.
      intros [] d5 s5 RNG5 ms5 (E5 & -> & -> & ->). injection E5 as ->.
       
      apply implMDA_prefix43.
      eapply (QB43 F FB RNG4 (hs43 d4 slot g' (h_n e)) s4 m4 c5 sv slot g' pv (Z.of_N b) out q);
        [exact CTX| exact S5| exact GS5| exact LN4| exact QE| exact LR|].
      intros y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m6 S6 PR6 LN6 ER6 EO6.
      pose proof (presFA_trans43 _ _ _ _ _ PR04 PR6) as PR06.
       
      unfold arm_regsSA.
      eapply (sa43_s5 _ RNG4 (V_A F) (wz (eofv g')) (wz (errnv g')) (wz (Z.of_N b)) (wz (nulv out)) m6 FR4 fc4).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply implMDA_bindD43.
      { eapply (NT43 F FB RNG4 d (hs43 d4 slot g' (h_n e)) s4 m6 sv kg (Z.of_N b) (nulv out) (errnv g') (eofv g') q pv out);
          [exact CTX| exact (ex_intro _ c5 S6)| exact RM5| exact KG| exact LR
          | destruct out; [left|right]; reflexivity | exact ER6| exact EO6| exact LN6| exact FRM4]. }
      cbv beta. intros [] d7 s7' RNG7 ms7 PO7. cbn [fst snd] in PO7. unfold nt_post43 in PO7.
      destruct PO7 as (FK7 & z0 & fc7 & m7 & RT7 & FRM7 & S7 & PR7 & RM7 & LN7).
      destruct RT7 as (ra7 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR7 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FK7) as FK07.
      pose proof (presFA_trans43 _ _ _ _ _ PR06 PR7) as PR07.
       
      assert (QR : 0 <= q < 2^64) by (rewrite QE; destruct out; simpl; pose proof scio43; lia).
      apply implMDA_prefix43. unfold arm_regsSA.
      eapply (sa43_s6 _ RNG7 q m7 FR7 fc7); [exact QR| |].
      +  
        intros QZ. destruct out as [l|]; [exfalso; rewrite QE in QZ; simpl in QZ; pose proof scio43; lia|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
        apply (implMDA_run43 RNG7 _ (fun d0 : DS => (DSL_LIBERR, d0))); [intros s0; reflexivity|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        eapply (post43 F FB RNG RNG7 d d7 s7' m m7 sv _ _ DSL_LIBERR (kg + 1));
          [exact FK07| exact S7| exact FRM7| unfold DSL_LIBERR; lia| exact PR07| exact RM7| lia].
      +  
        intros QNZ. destruct out as [l|]; [| exfalso; apply QNZ; exact QE].
        destruct S7 as (c7 & S7c).
        eapply (SL43 F FB RNG7 d7 s7' m7 c7 sv l q); [exact CTX| exact S7c| exact LN7| exact QE|].
        intros w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 m8 S8 PR8 LN8.
        pose proof (presFA_trans43 _ _ _ _ _ PR07 PR8) as PR08.
         
        unfold arm_regsSA.
        eapply (sa43_s7 _ RNG7 (V_A F) (wz q) (wz (slen l)) m8 FR7 fc7).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta iota zeta.
        eapply implMDA_bindD43.
        { eapply (RP43 F FB RNG7 d d7 s7' m8 sv (kg + 1) l q);
            [exact CTX| exact (ex_intro _ c7 S8)| exact RM7| lia| exact LN8| exact QE| exact FRM7]. }
        cbv beta. intros [] d9 s9' RNG9 ms9 PO9. cbn [fst snd] in PO9. unfold rp_post43 in PO9.
        destruct PO9 as (FK9 & z1 & fc9 & m9 & RT9 & FRM9 & S9 & PR9 & RM9).
        destruct RT9 as (ra9 & n0 & n1 & n2 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR9 & ->).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK07 FK9) as FK09.
        pose proof (presFA_trans43 _ _ _ _ _ PR08 PR9) as PR09.
         
        apply (implMDA_run43 RNG9 _ (fun d0 : DS => (DSL_OK, d0))); [intros s0; reflexivity|].
        unfold arm_regsSA.
        eapply (sa43_s8 _ RNG9 m9 FR9 fc9).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        eapply (post43 F FB RNG RNG9 d d9 s9' m m9 sv _ _ DSL_OK (kg + 1 + 1));
          [exact FK09| exact S9| exact FRM9| unfold DSL_OK; lia| exact PR09| exact RM9| lia].
  Qed.

   
  Variable exit_kitA : mem -> Prop.
  Theorem SA_A43_proofx :
    arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 43%N.
  Proof.
    exact (arm_stmtSAx_of RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI
             exit_kitA 43%N sa43_core).
  Qed.
End Arm43SA.
