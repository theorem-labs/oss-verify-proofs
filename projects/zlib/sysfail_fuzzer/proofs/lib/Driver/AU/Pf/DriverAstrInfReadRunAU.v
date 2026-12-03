(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfChoiceStateAU DriverAstrInfInitRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfChoicesA InfLeafA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA InfChoiceStateA InfInitRunA A_wantinfWA A_sitesA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
Section Read.
Context {rc : runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (p:aptrA) (A:Z) (LA LBL:list ablk3) (er:word) (HA:Z->option Z).
Variables (ra t0 t1 t2 s1 s3 s4 s6 s7 s8 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR:bvmap 5 word) (fc:bv 32) (hn:Z).
Variables (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation fixed := (DriverAstrStreamLawsAU.fixed HA).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation data := (to_bytes (d_prog d)).
#[local] Abbreviation wb := (A_wantinfWA.wiA_wb c data).
#[local] Abbreviation c5 := (A_wantinfWA.wiA_v2 c).
#[local] Abbreviation d5 := (sd_pc d (mv_pc c5)).
Definition entry := MS (mkR ra (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) s1
  (wz q) a1 a2 a3 a4 a5 a6 a7 (wz V) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (ret_pc (wz A_wantinfWA.A_WI_RET_NEW)) fc None m (seg_rom psegsAUS).
Definition model := zliftD (amallocD resv) afreeD req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d5.
Definition native_post m5 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.i2w_postA AI (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.A_WI_RET_I2) (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A)
  (wz hn) (wz q) (wz V) (wz wb) s4 (wz SHB) s6 s7 s8 s9 s10 s11
  (ac_L F) R d5 s (ac_lb G++head) LBL (ac_fk G) HA (ac_lo F) q m5.
Definition ready m5 := MemInvAo fixed hp AI G R d5 s m5 c5 head LBL er /\ dframeA F FB lo mid sv m5 /\ dfkA FB m5 /\ presFA AI G (winArmSAU F FB) m m5 /\ ArmSpecSA.dinv d5 /\ munch (DriverAstrInfChoiceStateAU.writes F) m m5 /\ wmono psegsAUS m m5.
Theorem call Q : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> MemInvAo fixed hp AI G R d s m c head LBL er ->
  dframeA F FB lo mid sv m -> dfkA FB m -> ArmSpecSA.dinv d -> 0 < zlength (d_prog d) -> d_alloc_n d+1 < 2^31 -> frm0 fc ->
  rw_cells psegsAUS m q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.fresh_zstreamA ->
  (forall m5, ready m5 -> forall r s' R' ms', native_post m5 r s' R' ms' -> InfLeafA.tleafA (model s) (ITree.Exc.Ok (r,s')) -> Q r s' R' ms') ->
  implMDA R model s Q entry.
Proof.
  intros ctx top fake len fp reserved inv frame fk di prog ticks fc0 fresh done.
  pose proof inv as (_ & _ & wf & _ & _ & heap & _). pose proof (vw_cur _ wf) as cursor.
  assert (closed : MemInvAc fixed hp AI G R d s m c) by (apply MemInvAc_iff;now exists head,LBL,er).
  pose proof (ProgramInputA.available fixed hp AI F FB R d s m c ctx top fake fp closed prog) as
    (vat & pay & mi & pre & stk0 & _ & _ & _ & pay_base & plen & shb & vshadow & pshadow & vrange & prange & vlo & stkr & img & vf & vsh & pf & psh & _).
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof ctx as (_ & floor & depth & height & ceil & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  pose proof (@ATOP_lo rc) as low. pose proof (@ATOP_hi rc) as high.
  assert (vt : V + SAU_V_SIZE <= ATOP) by (change (V_A G+SAU_V_SIZE<=ATOP);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top;[exact site|exact heap]).
  pose proof (StreamAreaA.geometry G R s m p A LA LBL heap) as (_ & ptr & _).
  assert (vpos : 0 <= V) by (assert (0<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (vm_compute;discriminate);lia).
  assert (vword:zu64 V) by (clear - vpos vt high;unfold zu64,SAU_V_SIZE in *;lia).
  unfold entry. replace (ret_pc (wz A_wantinfWA.A_WI_RET_NEW)) with (wz A_wantinfWA.A_WI_RET_NEW) by (apply bv_eq;vm_compute;reflexivity). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply A_wantinfWA.wi_choiceA with (lo:=ac_lo F) (v:=c) (P:=data) (q:=q);
    first [assumption|solve [lia]|solve [eapply rng_sub';[exact stkr|lia]]|solve [unfold zu64,SAU_V_SIZE;lia]
      |solve [apply (proj1 (stk_split psegsAUS m (ac_lo F) (sp + -64) sp stk0 ltac:(lia)))]
      |solve [right;unfold VSIZE,SAU_V_SIZE in *;lia]|idtac].
  intros m5 a14 a15 raw mono mi5 vat5. repeat match goal with |- _ -> _ => intro end.
  assert (writes : munch (DriverAstrInfChoiceStateAU.writes F) m m5) by (intros a outside0;apply raw;cbn [DriverAstrInfChoiceStateAU.writes outside] in outside0 |- *;intuition lia).
  destruct (DriverAstrInfChoiceStateAU.move F FB R s d m m5 c p A LA LBL er HA lo mid sv ctx top fake len inv frame fk di ltac:(lia) vat5 writes mono mi5)
    as (inv5 & frame5 & fk5 & keep & di5).
  pose proof (DriverAstrInfChoiceStateAU.stream_word F FB R s d m m5 c p A LA LBL er HA ctx top fake inv fresh writes mono) as cell5.
  destruct (InfChoicesA.window c data) as (win_ok & legal).
  apply ExecF.evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - apply InfLeafA.implMDA_leaves. eapply (DriverAstrInfInitRunAU.run resv F FB R d5 s m5 c5 LA LBL p A HA er);
      first [exact ctx|exact top|exact fp|exact reserved|exact inv5|exact di5|exact ticks|exact fc0|exact cell5|exact legal|solve [lia]|vm_compute;reflexivity].
  - intros r s' R' ms' (post & leaf). apply (done m5);[repeat first [assumption|split;[assumption|]]|exact post|exact leaf].
Qed.
End Read.
