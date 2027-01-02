(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require RealOutFrameA RealHandleA CoreCallsA
  InflateCopyBodyA.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateMissingA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel MutateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Import ListNotations.
Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.hgetN_siteSA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.RealOutFrameA.
Module Handle := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.RealHandleA.
Module Missing := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateMissingA.
Local Notation kind := MutateModel.kind.
Local Notation wz := (Z_to_bv 64).

Section Lookup.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint) (d0 d:DS) (s:PStateA)
  (m0 m:mem) (c:vmc) (bit:bool) (mode:N) (s6 s7 s8 s9 s10 s11:word).
Let sp:=ac_s1 F.
Let G:=arm_ctxA F FB.
Local Notation kept := (presFA AI G (winArmSA F FB)).
Local Notation mutate := (ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Local Notation final := (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R R'
   /\ arm_postSA LR HP AI F FB 27 d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms').
Local Notation regs ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
 (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
Definition saved (mx:mem) := rw_cells psegsAS mx (sp+72) [C8 (wz (kind bit));C8 (wz (Z.of_N mode))].
Definition live := forall i e dx nx mx cx pv ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
  MutateModel.source d0=(bit,mode,Some (i,e),dx) -> dx=sd_pc d nx -> cx=set_pc c nx ->
  (i<16)%N -> e=nthN i (d_h d) h_empty -> h_kind e=kind bit -> h_p e<>None -> HP (h_p e) pv ->
  0<pv<2^64 -> pv=nthN i (pws c) 0 -> 0<h_n e<2^64 ->
  MemInvAc LR HP AI G R dx s mx cx -> Frame.frame F FB sv mx (wz (h_n e)) -> dfkA FB mx ->
  kept m0 mx -> saved mx -> frm0 fc ->
  implMDA R (mutate d0) s final
    (MS (regs ra t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
       fr (wz Missing.lookup_return) fc None mx (seg_rom psegsAS)).

Theorem run t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  InflateCopyBodyA.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c ->
  Frame.frame F FB sv m (wz 0) -> dfkA FB m -> kept m0 m -> saved m ->
  (exists d1,FlagModel.flagD d0=(bit,d1) /\ A_hsiteSA.choiceDA 3 d1=(mode,d)) ->
  dinv d -> d_pc d0<=d_fe d0 -> 0<zlength (d_prog d) -> frm0 fc -> live ->
  implMDA R (mutate d0) s final
    (MS (regs (wz Missing.lookup_return) t0 t1 t2 (wz (V_A F)) (wz (kind bit)) (wz (sp+112)) a3 a4 a5 a6 a7 t3 t4 t5 t6)
       fr (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)).
Proof.
  intros ctx fp current frame fake kept0 saved0 (d1 & flag & choice) valid bound program rounding next.
  pose proof ctx as (ok & top & block & len & _).
  assert (site:actx_siteA G) by exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)).
  pose proof (Handle.cell F FB R d s m c sv (wz 0) ok top fp current frame) as slot.
  pose proof (CoreCallsA.hgetN_call G R d s m c (kind bit) sp (sp+112) (wz 0) (wz Missing.lookup_return)
    (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz sp) a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    site fp current program ltac:(destruct bit;cbn;tauto)
    ltac:(change (ac_sp G) with (ac_sp F);unfold sp,H.HGETN_DEPTH_SA,ARM_STACK_A,SA_DS_FRAME in *;lia)
    ltac:(change (ac_sp G) with (ac_sp F);unfold sp;lia) slot) as native.
  unfold implMDA in native. rewrite ArmKitM1SA.dsl_hget_runA in native.
  destruct (ArmKitM1SA.hgetDA (kind bit) d) as [w dx] eqn:lookup.
  assert (selection:MutateModel.source d0=(bit,mode,w,dx)).
  { unfold MutateModel.source. now rewrite flag,choice,lookup. }
  apply InflateCopyBodyA.implMDA_prefix23. unfold arm_regsSA.
  eapply ExecF.evtF_cut;[exact native|]. intros ms [_ post].
  destruct post as (ra & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & _ & state & current' & ptr & hit & written & mono & _).
  cbn [fst snd] in *. replace (ret_pc (wz Missing.lookup_return)) with (wz Missing.lookup_return)
    by (apply bv_eq;vm_compute;reflexivity).
  replace (sp+112+8) with (sp+120) in written by lia.
  change (munch (Frame.windows F 16) m mx) in written.
  set (size := match w with None=>wz 0|Some (_,e)=>wz (h_n e) end).
  assert (cell:rw_cells psegsAS mx (sp+112) [C8 size]).
  { destruct w as [[i e]|];unfold size;tauto. }
  destruct (Frame.keep_after F FB R d s m mx c sv (wz 0) size 16 ok top block len ltac:(lia)
    current fake frame written mono cell) as (frame' & fake' & kept1).
  destruct (Frame.pack F FB sv mx size frame') as (lo & mid & df).
  pose proof (InflateCopyBodyA.presFA_trans23 AI G (winArmSA F FB) m0 m mx kept0 kept1) as preserved.
  apply ExecF.evtF_done.
  destruct w as [[i e]|].
  - destruct hit as (small & handle & tag & obj & rep & positive & size_cell).
    destruct (Z.eq_dec (h_n e) 0) as [zero|nz].
    + eapply (Missing.empty resv F FB R d0 dx s m0 mx _ lo mid sv bit mode (Some (i,e)));
       first [reflexivity|eassumption|right;exact zero|rewrite <-zero;exact size_cell|lia].
    + assert (in_table:In e (d_h d)).
      { rewrite handle,KitFacts.nthN_nth. apply nth_In. rewrite (vw_h_len _ (di_wf _ valid));lia. }
      pose proof (vw_h _ (di_wf _ valid)) as sizes. rewrite Forall_forall in sizes.
      specialize (sizes e in_table). eapply next;first [exact state|reflexivity|eassumption|unfold size in frame';exact frame'|lia|unfold saved in *;eapply rw_cells_transport;[exact saved0|exact written|exact mono|];
      pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F ok));pose proof ok as (_ & low & room & _);
      unfold Frame.windows;cbn [disjoint_from cells_size csize fst snd];unfold sp,ARM_STACK_A,SA_DS_FRAME,SA_V_SIZE in *;intuition lia].
  - eapply (Missing.skip resv F FB R d0 dx s m0 mx lo mid sv bit mode None);
      first [eassumption|exact I|exists (set_pc c (if d_pc d <? d_fe d then d_pc d+1 else d_pc d));exact current'].
Qed.
End Lookup.
