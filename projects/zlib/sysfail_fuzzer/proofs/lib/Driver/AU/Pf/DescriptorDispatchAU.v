(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk RunConst Arr Cells Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA DriverRuntimeKitA DriverCallerFrameA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorMemoryAU DescriptorModeEntryAU DescriptorEndsAU DescriptorSelectAU RealOutFrameAU DescriptorRouteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Mem:=DescriptorMemoryAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Module E:=DescriptorEndsAU.
Section Select.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
  (lo mid:list BvBase.byte) (sv:list word) (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word).
Context (ctx:E.context resv F fb R d s m c lo mid sv la lbl err)
  (goal:machine_state -> Prop) (exits:E.routes resv F fb R d m c goal).
#[local] Abbreviation regs := (arm_regsSAU F fb).
#[local] Abbreviation live := (E.live F fb d m c).
#[local] Abbreviation command := (E.action resv d).
#[local] Abbreviation capture := (E.capture resv F fb R d s m c lo mid sv la lbl err ctx).
#[local] Abbreviation join := (proj1 exits).
#[local] Abbreviation dd q := (sd_pc d q).
#[local] Abbreviation vm := (V_A F).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation saved11 := (wz vm).
Local Notation pc off := (wz (addr! (AddrAUS.f_dsl_step+off))).
#[local] Abbreviation advance := (DescriptorSelectAU.advance resv F fb R d s m c lo mid sv la lbl err ctx).
#[local] Abbreviation handle := (DescriptorSelectAU.handle resv F fb R d s m c lo mid sv la lbl err ctx goal exits).
#[local] Abbreviation bytes := (DescriptorSelectAU.bytes resv F fb R d s m c lo mid sv la lbl err ctx goal exits).
Lemma local_word mx q : live mx q -> exists word,rw_cells segs mx (sp+112) [C8 word] /\ rng R (sp+112) 8 /\
  0<=sp /\ sp+120<2^47.
Proof.
  intros state. destruct (capture mx q state) as (buf & named & (_ & _ & saved & _) & _).
  destruct (RealOutFrameAU.open_frame F fb sv mx saved) as (word & lo' & hi' & _ & local & _).
  pose proof ctx as [ok stack fake _ fp _ _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof ok as (_ & lower & room & upper & top & _ & _ & reserved & _). pose proof (@ATOP_lo rc). exists word.
  unfold SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *. split;[exact local|]. split;[|lia].
  eapply rng_sub;[exact (proj1 fp)|lia|lia].
Qed.
Lemma clear mx my q : live mx q -> munch [(sp+112,sp+120)] mx my -> wmono segs mx my -> mem_inv segs my -> live my q.
Proof.
  intros state store mono good. pose proof state as (limit & [vat _ _ _] & _).
  pose proof ctx as [ok stack fake _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof ok as (_ & _ & room & _). pose proof (GzipOpenModeFrameAU.below F fb ok fake) as [below _].
  eapply advance;[exact state| |lia|exact store|exact mono|exact good|].
  - intros addr off;cbn [Mem.operands outside] in *;tauto.
  - unfold VAT in *. eapply rw_cells_transport;[exact vat|exact store|exact mono|]. rewrite vcells_size.
    cbn [disjoint_from]. unfold SAU_DS_FRAME,SAU_V_SIZE,VSIZE,ARM_STACK_A in *;lia.
Qed.
Lemma select (src:N) mx q ra t0 t1 t2
  a1 a2 a3 a4 a5
  a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  live mx q -> (src<4)%N -> frm0 fc -> command=DescriptorModel.after_source resv src (dd q) ->
  evtF segs R goal (MS (regs (wz (Z.of_N src)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz 1) a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 saved11 t3 t4 t5 t6) fr (pc 0x7dc) fc None mx (seg_rom segs)).
Proof.
  intros state small frm chosen.
  pose proof ctx as [_ _ _ _ fp _ _ _ _ _ _ _ _ _ _ _ _ _]. pose proof state as (_ & [_ valid _ _] & _).
  pose proof (proj1 (proj2 (proj2 fp))) as image.
  destruct (local_word mx q state) as (word & old & range & bottom & top).
  unfold arm_regsSAU. eapply DescriptorRouteAU.select;[lia|exact bottom|exact top|exact image|exact valid|exact old|exact range| | | |].
  - intros code my cell write mono good. assert (src=0%N) by lia. subst src.
    eapply handle with (rcw:=wz 0);[eapply clear;eassumption|exact cell|exact frm|exact chosen].
  - intros code. assert (src=1%N) by lia. subst src. eapply (bytes false);eassumption.
  - intros code. assert (src=2%N) by lia. subst src. eapply (join 2%N);[exact state|lia|lia|exact frm|].
    rewrite chosen;apply DescriptorModel.two.
  - intros code. assert (src=3%N) by lia. subst src. eapply (bytes true);eassumption.
Qed.
End Select.
