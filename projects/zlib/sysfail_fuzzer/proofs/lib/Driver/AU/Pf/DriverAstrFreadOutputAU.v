(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadFinishAU DriverAstrFreadPrintSpillsAU DriverAstrGetsDataAU DriverAstrRepAU.
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk RunConst MState PropExec ZBridge Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadFinishAU DriverAstrFreadPrintSpillsAU DriverAstrGetsDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A40_proof.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation buf := AddrAUS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Lemma keep_spill base m mx off w :
  0<=base -> base+96<=2^64 -> 0<=off<=88 ->
  (forall a, base<=a<2^64 -> mx (Mem.wa a)=m (Mem.wa a)) -> wmono image m mx ->
  rw_cells image m (base+off) [C8 w] -> rw_cells image mx (base+off) [C8 w].
Proof.
  intros low high offset saved mono cell.
  eapply rw_cells_transport with (W:=[(0,base)]);[exact cell| |exact mono|].
  - intros x [away _]. pose proof (bv_unsigned_in_range 64 x) as bounds. change (0<=bv_unsigned x<2^64) in bounds. change (~(0<=bv_unsigned x<base)) in away.
    specialize (saved (bv_unsigned x) ltac:(lia)). replace (Mem.wa (bv_unsigned x)) with x in saved;
      [exact saved|apply bv_eq;rewrite Mem.wa_unsigned by lia;reflexivity].
  - cbn [disjoint_from fst snd]. split;[right;lia|exact I].
Qed.

Section Driver.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0:ExecF.footprint) (d0:DS) (m0:word->option byte) (sv:list word).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Local Notation post := (DriverAstrFreadFinishAU.post F FB R0 d0 m0 sv).
Definition line (overflow:bool) size items result err eof :=
  SU_A40_proof.line40 (if overflow then 0 else size) (if overflow then 0 else items) (Z.b2z overflow) result err eof.
Definition output overflow size items result err eof bytes : DslMonad.MD PStateA AsanCtrl.aptr zt zobj Z :=
  bindD (znote psa_so set_so_psa (line overflow size items result err eof))
        (fun _=>DriverAstrFreadFinishAU.output overflow result size items err bytes).
Theorem from_note R d s m c k p (overflow:bool) result size items err eof bytes
    (t0 t1 t2 s5 s8 s9 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  List.length sv=13%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> frm0 fc -> d_pc d<=d_fe d ->
  pres m0 m -> ArmKitPA.mfSA k d0 d -> 0<=k<=62 -> d_out_bytes d+478<2^63 ->
  0<=result<2^64 -> 0<=size<2^64 -> 0<=items<2^64 -> -2^31<=err<2^31 -> -2^31<=eof<2^31 ->
  (overflow=false -> rw_cells image m (ac_s1 F+72) [C8 (wz items)]) ->
  (overflow=false -> rw_cells image m (ac_s1 F+80) [C8 (wz size)]) -> rw_cells image m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  (overflow=false -> 0<result -> let bs:=firstn (Z.to_nat (result*size)) bytes in
    zlength bs=result*size /\ 0<=zlength bs<=32768 /\ Forall (fun x=>0<=x<256) bs /\ bytes_at image m buf (to_bytes bs)) ->
  impl R (output overflow size items result err eof bytes d) s post
    (MS (arm_regsSAU F FB s5 (pc 0x3ac4) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0x23640)
      (wz (if overflow then 0 else size)) (wz (if overflow then 0 else items)) (wz (Z.b2z overflow))
      (wz result) (wz err) (wz eof) (wz (Z.b2z overflow)) (wz p) s8 s9 (wz err) (wz result) t3 t4 t5 t6)
      fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom image)).
Proof.
  intros ok sp block len growing fp mem frame fake inv frm cursor kept ticks budget room rr sr ir er ef count width vm_cell data.
  unfold output,bindD at 1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  { unfold line. eapply DriverAstrFreadPrintSpillsAU.line;try solve [eassumption|lia|destruct overflow;cbn;lia]. }
  intros [u dx] sx Rx ms (fpk & val & fy & my & cy & ret & frm' & fp' & mem' & frame' & fake' & preserved & step & inv' & writes & mono & above).
  destruct ret as (ry & y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & fr' & ->).
  pose proof ok as (align & low & dep & sab & ab & _ & _ & top & _).
  assert (geometry:0<=ac_s1 F /\ ac_s1 F+96<=2^64 /\ ac_s1 F mod 8=0).
  { pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SAU_DS_FRAME in *. Z.div_mod_to_equations;lia. }
  destruct geometry as (base & limit & alignment).
  assert (footprint:forall off,0<=off<=88 -> ExecF.rng Rx (ac_s1 F+off) 8).
  { intros off range. eapply ExecF.rng_sub;[exact (proj1 fp')| |];unfold ARM_STACK_A,SAU_DS_FRAME in *;lia. }
  assert (spill:forall off w,0<=off<=88 -> rw_cells image m (ac_s1 F+off) [C8 w] -> rw_cells image my (ac_s1 F+off) [C8 w]).
  { intros off w bound initial. eapply keep_spill;eassumption. }
  eapply DriverAstrFreadFinishAU.after_note with (k:=k+1) (c:=cy);try solve [eassumption|lia|apply footprint;lia
    |intro normal;eapply spill;[lia|eauto]|eapply spill;[lia|eassumption]].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
  - eapply ASpPresSAU.presFA_trans;eassumption.
  - apply ArmKitPA.mf_transA with (d':=d);eassumption || lia.
  - pose proof (ArmKitPA.mf_out_bytesA _ _ _ step);lia.
  - destruct mem' as (la & lb & errno & opened);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto.
  - intros normal positive. destruct (data normal positive) as (length_ok & fits & octets & buffer).
    split;[exact length_ok|]. split;[exact fits|]. split;[exact octets|].
    eapply DriverAstrGetsDataAU.buffer_unchanged;[exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block))|exact fits|exact buffer|exact writes].
Qed.
End Driver.
