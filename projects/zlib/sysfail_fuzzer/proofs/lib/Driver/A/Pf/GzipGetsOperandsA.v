(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame RTlsA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AKit ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2 SA_A43_proof SA_A43_walk SA_A50_lib GetGzipA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16 U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Module Op := SA_A43_proof.
Module W := SA_A43_walk.
Module Bound := ArmKitM1SA.
Section Operands.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition next (d:DS) := sd_pc d (if d_pc d <? d_fe d then d_pc d+1 else d_pc d).
Definition length_arg (d:DS) := Bound.boundedDA DslZlibS.SC_IO (next d).

Theorem handle F FB R d s m sv t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Op.ctx43 resv F FB sv -> Op.st43 lr hp AI F FB R d s m sv -> Op.room43 d 0 d -> frm0 fc ->
  implMDA R (Op.mHG43 d) s
    (fun r sx Rx ms=>Op.hg_post43 lr hp AI F FB R d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) sx Rx ms /\ snd r=next d)
    (MS (arm_regsSA F FB (wz 2) (wz W.SA43_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5) (wz 0)
      a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_hget) fc None m (seg_rom image)).
Proof.
  intros (ok & top & fb & len & _) (c & fp & mem & frame & fake) ((room & live) & gz & marks & inv) frm.
  eapply implMDA_mono.
  - eapply GetGzipA.get with (c:=c)(sv:=sv);try eassumption.
    + apply bv_eq;vm_compute;reflexivity.
    + exact (proj1 room).
  - intros [w dx] sx Rx ms (fk & -> & eqd & p & fy & mx & ret & frm' & fp' & mc & fr' & fake' & kept & mf & di & pos & found).
    cbn [fst snd] in *. split;[|exact eqd]. unfold Op.hg_post43.
    split;[exact fk|]. eexists p,fy,mx,_. split;[exact ret|]. split;[exact frm'|].
    split;[exact (conj fp' (conj mc (conj fr' fake')))|]. split;[exact kept|].
    split;[exact (conj (conj room live) (conj gz (conj mf di)))|].
    destruct w as [[i e]|];[|exact found].
    destruct found as (g & positive & idx & _ & _ & payload & selected & word). unfold Op.hfound43,Op.hslot43.
    exact (conj positive (conj idx (conj selected (conj (ex_intro _ g payload) word)))).
Qed.

Theorem bounded F FB R d0 d s m c sv w p t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv -> Op.room43 d0 0 d -> frm0 fc -> Op.hfound43 d c w p ->
  implMDA R (Op.mBD43 d) s
    (fun r sx Rx ms=>Op.bd_post43 lr hp AI F FB R d0 m sv w p s7 s8 s9 s10 s11 (fst r) (snd r) sx Rx ms /\
      r=Bound.boundedDA DslZlibS.SC_IO d)
    (MS (arm_regsSA F FB (wz 2) (wz W.SA43_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
      (wz p) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_u16) fc None m (seg_rom image)).
Proof.
  intros (ok & sp & block & len & _) (fp & mem & (lo & mid & frame) & fake) (room & gz & mf & inv) frm found.
  assert (live:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact (proj2 room)).
  destruct (ProgramInputA.available lr hp AI F FB R d s m c ok sp block fp mem live) as
    (v & prog & valid & pre & stack & deep & floor & apart & ending & pos & shadow & vsh & psh & vr & pr & vi & rs & ri & rv & rvs & rp & rps & rel & wf).
  set (bytes:=to_bytes (d_prog d)) in *. set (u:=H_u16.u16_val c bytes). set (off:=H_u16.u16_pc c bytes).
  pose proof (SA_A05_proof_2.cursor16_model05 hp _ _ d c rel wf) as (get & limit & width).
  pose proof (SA_A50_lib.u16_simA hp _ _ d c rel wf) as (uv & rel' & wf' & keep & step).
  change (Bound.u16DA d=(u,sd_pc d off)) in get. change (ArmKit25SA.prstep d (snd (Bound.u16DA d))) in step. rewrite get in step.
  apply (Op.implMDA_run43 R _ (fun d'=>Bound.boundedDA DslZlibS.SC_IO d'));[apply Bound.dsl_bounded_runA|].
  unfold arm_regsSA. eapply evtF_mono.
  - eapply (A_u16f.dsl_u16_specA R (ac_s1 F) (V_A F) c bytes (ac_lo F) m fr fc);eassumption.
  - intros ms (ret & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & writes & wm & valid' & cells & _).
    replace (ret_pc _) with (wz W.SA43_RET_U16) by (apply bv_eq;vm_compute;reflexivity).
    destruct (LocalCursorA.advance lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_frame) ltac:(operation_frame) F FB R d s m mx c sv lo mid off 16 ok sp block len mem frame fake
      ltac:(lia) limit cells writes wm valid') as (mc & frame' & fake' & pres).
    split;[|reflexivity]. unfold Bound.boundedDA. rewrite get. cbn [fst snd]. split;[apply AFpZone.fpk_refl|].
    exists u,fc,mx,(set_pc c off). split;[unfold Op.ret43,arm_regsSA;repeat eexists|].
    split;[exact frm|]. split;[exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid frame')) fake')))|]. split;[exact pres|].
    assert (cursor:d_pc d<=d_fe d) by (pose proof (ArmKitPA.mf_pcA _ _ _ mf);lia).
    split.
    + split;[exact room|]. split;[exact gz|]. split.
      * change 0 with (0+0). eapply ArmKitPA.mf_transA;[exact mf|eapply SA_A50_lib.prstep_mfA;eassumption|lia|lia].
      * eapply ArmKit25SA.prstep_dinv;eassumption.
    + split;[exact width|]. split;[|exact found]. change (Z.of_N (Z.to_N u mod 32769)=u mod 32769).
      rewrite N2Z.inj_mod,Z2N.id;[reflexivity|exact (proj1 width)].
Qed.
End Operands.
