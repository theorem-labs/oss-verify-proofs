(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamAreaA ShadowKitA StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateInitCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamInitRunA StreamInitOutcomeA ASpPresSA AFpZoneSA PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import -(notations) DslZlibS ZIface DeflateState.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

#[local] Abbreviation AI := AInstanceFSA.AI_SA.
Section Initialize.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (before d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (p:aptrA) (A:Z) (LA LBL:list ablk3) (er:word) (HA:Z->option Z) (lo mid:list BvBase.byte) (sv:list word).
Variables (ra t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation fixed := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullAH HA).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Definition branch wb os zr d' s' R' m' :=
 match os with
 | None => zr_rc zr<>Z_OK /\ MemInvAo fixed hp AI G R' d' s' m' c head LBL er /\
       exists ma, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.zmsg_defA (zs_msg (zr_strm zr)) ma /\ rw_cells psegsAS m' (q+48) [C8 (wz ma)]
 | Some ds => zr_rc zr=Z_OK /\ exists nb NL, MemInvAo (PendingStreamA.librepPendA (ZO_def (zr_strm zr) ds) q (wb+64) nb) hp AI G R' d' s' m' c head (NL++LBL) er
 end.
Definition state wb os zr d' s' R' m' :=
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ dinv d' /\ mfSA 5 d d' /\ DeflateNewFrameA.above F m m' /\
 dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSA F FB) m m' /\ -2^31<=zr_rc zr<2^31 /\
 branch wb os zr d' s' R' m'.
Definition post wb r s' R' ms' := let '((os,zr),d'):=r in
 exists y5 y6 y7 b1 b2 b3 b4 b5 b6 b7 y28 y29 y30 y31 fr fc' m',
 ms'=MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 s1 (wz (zr_rc zr)) b1 b2 b3 b4 b5 b6 b7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) fr (ret_pc ra) fc' None m' (seg_rom psegsAS) /\
 frm0 fc' /\ state wb os zr d' s' R' m'.
Theorem call lv wb ml st : actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> MemInvAo fixed hp AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
 d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> d_alloc_n d+5<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 rw_cells psegsAS m q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_i2wStmt.fresh_zstreamA ->
 -2^31<=lv<2^31 -> -2^31<=wb<2^31 -> -2^31<=ml<2^31 -> -2^31<=st<2^31 ->
 implMDA R (zliftD (amallocD resv) afreeD req_fa G0 (fun hk=>Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) lv Z_DEFLATED wb ml st) d) s (post wb)
 (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz q) (wz lv) (wz 8) (wz wb) (wz ml) (wz st)
     (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_i2wStmt.A_ZLIB_VERSION_A) (wz 112) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     FR (wz AddrAS.f_deflateInit2_) fc None m (seg_rom psegsAS)).
Proof.
 intros ctx top fake len fp reserved inv origin arena handles table blocks frame fk di ticks even f0 fresh lvr wbr mlr str.
 pose proof ctx as (align & floor & depth & high & ceil & _). unfold SA_DS_FRAME in top. unfold ARM_STACK_A in depth.
 pose proof (actx_site_pushA F FB ctx fake) as site.
 assert (closed:MemInvAc fixed hp AI G R d s m c) by (apply MemInvAc_iff;now exists head,LBL,er).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
 - eapply (StreamInitRunA.run_at resv F FB R d s m c LA LBL p A HA er);
    first [exact ctx|exact top|exact fp|exact reserved|exact inv|exact di|exact ticks|exact even|exact f0|exact fresh|exact lvr|exact wbr|exact mlr|exact str|solve [lia]|Z.div_mod_to_equations;lia].
 - intros [[os zr] d'] s' R' ms' raw.
   pose proof (StreamInitOutcomeA.close G p A HA R s m before d c LA LBL er sp wb ra (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 os zr d' s' R' ms'
     site inv origin arena handles table blocks ltac:(change (ac_lo F<=sp<=ac_sp F);lia) di ticks raw) as out.
   destruct raw as (_ & y5 & y6 & y7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & fr & fc' & m' & nb & nl & -> & f0' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rc_range & branch).
   destruct out as (grown & valid & mf & above & keep & ends). cbn [ms_mem MS] in *.
   assert (fp':fpA F R') by (change (fpA G R');eapply AFpZoneSA.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]).
   assert (pres:presFA AI G (winVA G) m m') by (eapply ASpPresSA.presFA_weaken;[exact keep|tauto]).
   destruct (DeflateNewFrameA.keep F FB R d s m m' c fixed lo mid sv ctx top fake len closed frame fk above pres) as (frame' & fk' & kept).
   do 17 eexists. split;[reflexivity|]. split;[exact f0'|]. unfold state.
   split;[exact grown|]. split;[exact fp'|]. split;[exact valid|]. split;[exact mf|]. split;[exact above|].
   split;[exact frame'|]. split;[exact fk'|]. split;[exact kept|]. split;[exact rc_range|].
   destruct os as [ds|];[exact ends|]. destruct ends as [bad after]. split;[exact bad|]. split;[exact after|].
   destruct branch as (_ & _ & _ & msg & _);exact msg.
Qed.
End Initialize.
