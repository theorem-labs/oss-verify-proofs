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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_minvA ArmLocalKitSA DriverRuntimeKitA DriverCallerFrameA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DescriptorMemoryA DescriptorModeEntryA DescriptorEndsA DescriptorSelectA RealOutFrameA DescriptorRouteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Mem:=DescriptorMemoryA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAS.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Module E:=DescriptorEndsA.
Section Select.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
  (lo mid:list BvBase.byte) (sv:list word) (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word).
Context (ctx:E.context resv F fb R d s m c lo mid sv la lbl err)
  (goal:machine_state -> Prop) (exits:E.routes resv F fb R d m c goal).
#[local] Abbreviation regs := (arm_regsSA F fb).
#[local] Abbreviation live := (E.live F fb d m c).
#[local] Abbreviation command := (E.action resv d).
#[local] Abbreviation capture := (E.capture resv F fb R d s m c lo mid sv la lbl err ctx).
#[local] Abbreviation join := (proj1 exits).
#[local] Abbreviation dd q := (sd_pc d q).
#[local] Abbreviation vm := (V_A F).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation saved11 := (wz SHB).
Local Notation pc off := (wz (addr! (AddrAS.f_dsl_step+off))).
#[local] Abbreviation advance := (DescriptorSelectA.advance resv F fb R d s m c lo mid sv la lbl err ctx).
#[local] Abbreviation handle := (DescriptorSelectA.handle resv F fb R d s m c lo mid sv la lbl err ctx goal exits).
#[local] Abbreviation bytes := (DescriptorSelectA.bytes resv F fb R d s m c lo mid sv la lbl err ctx goal exits).
Lemma local_word mx q : live mx q -> exists word,rw_cells segs mx (sp+112) [C8 word] /\ rng R (sp+112) 8 /\
  0<=sp /\ sp+120<2^47.
Proof.
  intros state. destruct (capture mx q state) as (buf & named & (_ & _ & saved & _) & _).
  destruct (RealOutFrameA.open_frame F fb sv mx saved) as (word & lo' & hi' & _ & local & _).
  pose proof ctx as [ok stack fake _ fp _ _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof ok as (_ & lower & room & upper & top & _ & _ & reserved & _). pose proof (@ATOP_lo rc). exists word.
  unfold SA_DS_FRAME,ARM_STACK_A,ATOP_MIN in *. split;[exact local|]. split;[|lia].
  eapply rng_sub;[exact (proj1 fp)|lia|lia].
Qed.
Lemma clear mx my q : live mx q -> munch [(sp+112,sp+120)] mx my -> wmono segs mx my -> mem_inv segs my -> live my q.
Proof.
  intros state store mono good. pose proof state as (limit & [vat _ _ _] & _).
  pose proof ctx as [ok stack fake _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof ok as (_ & _ & room & _). pose proof (GzipOpenModeFrameA.below F fb ok fake) as [below _].
  eapply advance;[exact state| |lia|exact store|exact mono|exact good|].
  - intros addr off;cbn [Mem.operands outside] in *;tauto.
  - unfold VAT in *. eapply rw_cells_transport;[exact vat|exact store|exact mono|]. rewrite vcells_size.
    cbn [disjoint_from]. unfold SA_DS_FRAME,SA_V_SIZE,VSIZE,ARM_STACK_A in *;lia.
Qed.
Lemma zero mx q ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 rcw s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  live mx q -> frm0 fc -> command=DescriptorModel.after_source resv 0 (dd q) ->
  evtF segs R goal (MS (regs rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 saved11 t3 t4 t5 t6) fr (pc 0x2c30) fc None mx (seg_rom segs)).
Proof.
  intros state frm chosen. destruct (local_word mx q state) as (word & old & range & bottom & top).
  pose proof ctx as [_ _ _ _ fp _ _ _ _ _ _ _ _ _ _ _ _ _]. pose proof state as (_ & [_ valid _ _] & _).
  unfold arm_regsSA. eapply DescriptorRouteA.handle_lookup;[exact bottom|exact top|exact (proj1 (proj2 (proj2 fp)))|exact valid|exact old|exact range|].
  intros my cell write mono good. eapply handle;[eapply clear;eassumption|exact cell|exact frm|exact chosen].
Qed.
Lemma select (src:N) mx q ra t0 t1 t2
  rcw
  a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  live mx q -> (src<4)%N -> frm0 fc -> command=DescriptorModel.after_source resv src (dd q) ->
  evtF segs R goal (MS (regs rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (vm+16)) (wz (Z.of_N src))
    (wz (Z.shiftr (vm+16) 3+SHB)) (wz (mv_frame_end c)) (wz (Z.shiftr vm 3+SHB)) (wz 1) a6 a7
    s6 s7 s8 s9 s10 saved11 t3 t4 t5 t6) fr (pc 0x858) fc None mx (seg_rom segs)).
Proof.
  intros state small frm chosen.
  pose proof ctx as [_ _ _ _ fp _ _ _ _ _ _ _ _ _ _ _ _ _]. pose proof state as (_ & [_ valid _ _] & _).
  pose proof (proj1 (proj2 (proj2 fp))) as image.
  unfold arm_regsSA. eapply DescriptorRouteA.select;[lia|exact image| | | |].
  - intros code. assert (src=0%N) by lia. subst src. eapply zero;eassumption.
  - intros code. assert (src=1%N) by lia. subst src. eapply (bytes false);eassumption.
  - intros code. assert (src=2%N) by lia. subst src. eapply (join 2%N);[exact state|lia|lia|exact frm|].
    rewrite chosen;apply DescriptorModel.two.
  - intros code. assert (src=3%N) by lia. subst src. eapply (bytes true);eassumption.
Qed.
End Select.
