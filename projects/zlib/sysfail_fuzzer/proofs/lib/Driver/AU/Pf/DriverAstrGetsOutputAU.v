(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Image Mem MState PropExec Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS LibRepA ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralReportAU BufferSourceAU DriverAstrGetsDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrGetsContextAU GzipGetsOneInputsAU DriverAstrGetsCallAU GzipGetsLineAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A39_note SU_A43_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrSystemAU.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation buf := AddrAUS.d_sc_io.
Local Notation what := (DslBytes.s "  line"%string).
Local Notation image := psegsAUS.
Local Notation MD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Output.
Context {rc:runConstT}.
Local Theorem write_line F FB R (d:dstate AsanCtrl.aptr zt zobj) s m (c:vmc) sv (ret:Z) (bs:list Z)
    (kind t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  List.length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_out_bytes d+239<2^63 ->
  0<=zlength bs<=32768 -> Forall (fun x=>0<=x<256) bs -> bytes_at image m buf (to_bytes bs) -> frm0 fc ->
  MD R (zreport psa_so set_so_psa what 0 bs d) s (DriverAstrGetsDataAU.post F FB R d s m sv bs ret kind s6 s7 s8 s9 s10 s11)
    (MS (arm_regsSAU F FB kind (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz DriverAstrGetsContextAU.SA43_LINE)
      (wz 0) (wz buf) (wz (zlength bs)) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_report) fc None m (seg_rom image)).
Proof.
  intros rpc ok sp block saved fp mem frame fake inv room count bytes buffer frm.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block) as (site & free0 & free3 & _).
  destruct (DriverAstrGetsDataAU.buffer_bounds (arm_ctxA F FB) (ac_s1 F) (zlength bs) site count) as (bound & place).
  destruct (DriverAstrGetsDataAU.footprint_ranges F R (zlength bs) fp count) as (rng & shadow).
  assert (gs:glob_shzSAU m) by (destruct mem as (la & lb & er & opened);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  assert (clean:0<zlength bs -> shz image m buf (zlength bs)).
  { intro pos. exact (proj1 (BufferSourceAU.geometry false F R m (zlength bs) ltac:(change (0<zlength bs<=32769);lia) fp gs)). }
  pose proof ok as (align & low & dep & sab & ab & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrSystemAU.report (arm_ctxA F FB) R d s m c what bs DriverAstrGetsContextAU.SA43_LINE buf 0 (ac_s1 F));
    [exact site|exact fp|exact mem|exact free0|exact free3| | | |vm_compute;reflexivity|cbn;lia|lia|exact bytes|exact buffer|reflexivity|lia|exact bound|exact place|exact (fun _=>rng)|exact (fun _=>shadow)|exact clean|exact room|exact frm].
    all: cbn [arm_ctxA push_fkA ac_sp];unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia. }
  intros [u d'] sy ry ms (grow & raw).
  assert (len:0<=zlength (firstn 239 (DslState.report_line what 0 bs))<=239) by (unfold zlength;rewrite length_firstn;lia).
  eapply DriverAstrGetsDataAU.finish with (c:=c) (line:=firstn 239 (DslState.report_line what 0 bs));try solve [eassumption|lia|exact (proj1 len)|exact (proj2 len)].
Qed.
Local Lemma space d0 d k : SA_A43_proof.room43 d0 k d -> 0<=k<=61 -> d_pc d<=d_fe d /\ d_out_bytes d+239<2^63.
Proof.
  intros (((cursor & _ & room) & _) & _ & tick & _) bound.
  pose proof (ArmKitPA.mf_pcA _ _ _ tick);pose proof (ArmKitPA.mf_feA _ _ _ tick).
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ tick). unfold ARM_OUT_MAX,ARM_NOTES_MAX in room;lia.
Qed.
Local Lemma format : DriverAstrGetsCallAU.format_ok DriverAstrGetsContextAU.SA43_FMT SU_A43_note.ZF_gz_gets43.
Proof. vm_compute;reflexivity. Qed.

Theorem note_at_for (result_line:mem -> option (list Z) -> Prop) resv F FB R d0 d s m c sv k len nul q out err eof f t0 t1 t2 a6 a7 s10 s11 t3 t4 t5 t6 fr fc :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB R d s m c sv -> SA_A43_proof.room43 d0 k d ->
  0<=k<=60 -> 0<=len<=32768 -> (nul=0 \/ nul=1) ->
  -2^31<=err<2^31 -> -2^31<=eof<2^31 -> frm0 fc ->
  (forall mx, munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA (arm_ctxA F FB) (ac_s1 F)) m mx -> wmono image m mx -> result_line mx out) ->
  MD R (SA_A43_proof.mNT43 len nul err eof d) s
    (fun r sx Rx ms=>DriverAstrGetsContextAU.noted_with result_line F FB R d0 k m sv (wz q) (wz len) (wz f) (wz err) (wz nul) s10 s11 out (snd r) sx Rx ms)
    (MS (arm_regsSAU F FB (wz q) (wz DriverAstrGetsContextAU.SA43_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz DriverAstrGetsContextAU.SA43_FMT) (wz len) (wz nul)
      (wz err) (wz eof) a6 a7 (wz len) (wz f) (wz err) (wz nul) s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom image)).
Proof.
  intros (ok & top & blk & saved & _) (fp & mc & real & fake) room ticks capacity flag er eo frm restore.
  destruct (space d0 d k room ltac:(lia)) as (cursor & output).
  pose proof room as (arm & gz & tick & invariant).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (DriverAstrGetsCallAU.note F FB R d s m c sv DriverAstrGetsContextAU.SA43_RET_NOTE DriverAstrGetsContextAU.SA43_FMT SU_A43_note.ZF_gz_gets43
      (SU_A43_note.gg43_line len nul err eof) (SU_A43_note.gg43_args len nul err eof));try solve
      [eassumption|apply bv_eq;vm_compute;reflexivity|exact format|apply SU_A43_note.gg43_renders;lia|apply SU_A43_note.gg43_fp_calls|apply SU_A43_note.gg43_line_len;lia|apply SU_A43_note.gg43_line_bytes].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA SU_A43_note.gg43_args].
    repeat apply conj;first [apply SU_A39_note.arg_u39|apply SU_A39_note.arg_i39|exact I];lia. }
  intros [u dx] sx Rx ms (grew & rv & fx & mx & cx & ret & form & range & mem & frame & fk & kept & mf & inv & writes & mono).
  split;[exact grew|]. exists rv,fx,mx. split;[exact ret|]. split;[exact form|].
  split;[exists cx;exact (conj range (conj mem (conj frame fk)))|]. split;[exact kept|].
  split;[exact (conj arm (conj gz (conj (ArmKitPA.mf_transA k 1 d0 d dx tick mf ltac:(lia) ltac:(lia)) inv)))|].
  now apply restore.
Qed.

Theorem note_at resv F FB R d0 d s m c sv k len nul q out err eof f t0 t1 t2 a6 a7 s10 s11 t3 t4 t5 t6 fr fc :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB R d s m c sv -> SA_A43_proof.room43 d0 k d ->
  0<=k<=60 -> 0<=len<=32768 -> (nul=0 \/ nul=1) ->
  -2^31<=err<2^31 -> -2^31<=eof<2^31 -> GzipGetsLineAU.line m out -> frm0 fc ->
  MD R (SA_A43_proof.mNT43 len nul err eof d) s
    (fun r sx Rx ms=>DriverAstrGetsContextAU.noted_with GzipGetsLineAU.line F FB R d0 k m sv (wz q) (wz len) (wz f) (wz err) (wz nul) s10 s11 out (snd r) sx Rx ms)
    (MS (arm_regsSAU F FB (wz q) (wz DriverAstrGetsContextAU.SA43_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz DriverAstrGetsContextAU.SA43_FMT) (wz len) (wz nul)
      (wz err) (wz eof) a6 a7 (wz len) (wz f) (wz err) (wz nul) s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom image)).
Proof.
  intros ctx state room ticks capacity flag er eo initial frm.
  eapply note_at_for;try eassumption. intros mx writes mono. destruct ctx as (ok & top & blk & saved & _).
  destruct out as [raw|];[|exact I]. destruct initial as (nulled & chars & size & data).
  split;[exact nulled|]. split;[exact chars|]. split;[exact size|].
  eapply DriverAstrGetsDataAU.buffer_unchanged;[exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA _ _ ok blk))|change (0<=zlength raw<=32768);unfold zlength in *;lia|exact data|exact writes].
Qed.

Theorem note resv F FB R d0 d s m c sv err eof f t0 t1 t2 a6 a7 s10 s11 t3 t4 t5 t6 fr fc :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB R d s m c sv -> SA_A43_proof.room43 d0 0 d ->
  -2^31<=err<2^31 -> -2^31<=eof<2^31 -> DriverAstrGetsContextAU.line m (Some [0]) -> frm0 fc ->
  MD R (SA_A43_proof.mNT43 1 0 err eof d) s
    (fun r sx Rx ms=>DriverAstrGetsContextAU.noted F FB R d0 0 m sv (wz buf) (wz 1) (wz f) (wz err) (wz 0) s10 s11 (Some [0]) (snd r) sx Rx ms)
    (MS (arm_regsSAU F FB (wz buf) (wz DriverAstrGetsContextAU.SA43_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz DriverAstrGetsContextAU.SA43_FMT) (wz 1) (wz 0)
      (wz err) (wz eof) a6 a7 (wz 1) (wz f) (wz err) (wz 0) s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom image)).
Proof.
  intros ctx state room er eo (_ & byte) frm. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (note_at resv F FB R d0 d s m c sv 0 1 0 buf (Some [0]));first [eassumption|lia|now left|apply GzipGetsLineAU.one;exact byte]. }
  intros [u dx] sx Rx ms (grow & rv & fx & mx & ret & form & (cx & ready) & kept & bound & (_ & _ & _ & data)).
  split;[exact grow|]. exists rv,fx,mx. split;[exact ret|]. split;[exact form|].
  split;[now exists cx|]. split;[exact kept|]. split;[exact bound|]. split;[reflexivity|].
  destruct ready as (_ & (la & lb & erx & opened) & _). assert (buffers:sbufs_cellsA mx) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  destruct buffers as ((old & whole) & _). destruct (GzipGetsOneInputsAU.first_byte _ _ whole) as (byt & _ & wr).
  split;[split;[cbn;tauto|exact data]|exact wr].
Qed.

Local Lemma report_prefix resv F FB R d0 d s m c sv k raw t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB R d s m c sv -> SA_A43_proof.room43 d0 k d -> 0<=k<=61 -> 0<=zlength (GzipGetsLineAU.prefix raw)<=32768 ->
  Forall (fun b=>0<=b<256) (GzipGetsLineAU.prefix raw) -> bytes_at image m buf (to_bytes (GzipGetsLineAU.prefix raw)) -> frm0 fc ->
  MD R (SA_A43_proof.mRP43 raw d) s
    (fun r sx Rx ms=>DriverAstrGetsContextAU.reported F FB R d0 k m sv DriverAstrGetsContextAU.SA43_RET_REP (wz buf) s6 s7 s8 s9 s10 s11 (snd r) sx Rx ms)
    (MS (arm_regsSAU F FB (wz buf) (wz DriverAstrGetsContextAU.SA43_RET_REP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz DriverAstrGetsContextAU.SA43_LINE)
      (wz 0) (wz buf) (wz (zlength (GzipGetsLineAU.prefix raw))) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_report) fc None m (seg_rom image)).
Proof.
  intros (ok & top & blk & saved & _) (fp & mem & frame & fake) room ticks width values prefix frm. destruct (space d0 d k room ticks) as (_ & capacity).
  pose proof room as (arm & gz & tick & invariant). unfold SA_A43_proof.mRP43;fold (GzipGetsLineAU.prefix raw).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (write_line F FB R d s m c sv DriverAstrGetsContextAU.SA43_RET_REP (GzipGetsLineAU.prefix raw));first [eassumption|apply bv_eq;vm_compute;reflexivity]. }
  intros [u dx] sx Rx ms ((grow & rv & fx & mx & cx & ret & form & range & mc & fr' & fk & kept & mf & inv) & _).
  split;[exact grow|]. exists rv,fx,mx. split;[exact ret|]. split;[exact form|].
  split;[exists cx;exact (conj range (conj mc (conj fr' fk)))|]. split;[exact kept|].
  exact (conj arm (conj gz (conj (ArmKitPA.mf_transA k 1 d0 d dx tick mf ltac:(lia) ltac:(lia)) inv))).
Qed.

Theorem report_at resv F FB R d0 d s m c sv k raw t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB R d s m c sv -> SA_A43_proof.room43 d0 k d -> 0<=k<=61 -> GzipGetsLineAU.line m (Some raw) -> frm0 fc ->
  MD R (SA_A43_proof.mRP43 raw d) s
    (fun r sx Rx ms=>DriverAstrGetsContextAU.reported F FB R d0 k m sv DriverAstrGetsContextAU.SA43_RET_REP (wz buf) s6 s7 s8 s9 s10 s11 (snd r) sx Rx ms)
    (MS (arm_regsSAU F FB (wz buf) (wz DriverAstrGetsContextAU.SA43_RET_REP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz DriverAstrGetsContextAU.SA43_LINE)
      (wz 0) (wz buf) (wz (Z.of_nat (DeflateApi2.zstrlen raw))) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_report) fc None m (seg_rom image)).
Proof.
  intros ctx state room ticks source frm. destruct (GzipGetsLineAU.before_nul m raw source) as (chars & width & data).
  rewrite <- (GzipGetsLineAU.length_prefix raw (proj1 source)).
  apply bytes_at_app in data as (prefix & _). eapply report_prefix;first [eassumption|lia|idtac].
  eapply Forall_impl with (P:=fun b=>0<b<256);[intros b range;lia|exact chars].
Qed.

Theorem report resv F FB R d0 d s m c sv t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB R d s m c sv -> SA_A43_proof.room43 d0 1 d -> frm0 fc ->
  MD R (SA_A43_proof.mRP43 [0] d) s
    (fun r sx Rx ms=>DriverAstrGetsContextAU.reported F FB R d0 1 m sv DriverAstrGetsContextAU.SA43_RET_REP (wz buf) s6 s7 s8 s9 s10 s11 (snd r) sx Rx ms)
    (MS (arm_regsSAU F FB (wz buf) (wz DriverAstrGetsContextAU.SA43_RET_REP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz DriverAstrGetsContextAU.SA43_LINE)
      (wz 0) (wz buf) (wz 0) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_report) fc None m (seg_rom image)).
Proof.
  intros ctx state room frm. eapply (report_prefix resv F FB R d0 d s m c sv 1 [0]);first
    [eassumption|lia|change (0<=0<=32768);lia|solve [constructor]|idtac].
  apply bytes_at_nil;split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity].
Qed.
End Output.
