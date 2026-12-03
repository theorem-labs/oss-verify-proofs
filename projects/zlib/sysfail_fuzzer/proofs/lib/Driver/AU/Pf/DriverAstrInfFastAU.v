(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfLookupAU DriverAstrInfLookupFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA A_zallocA A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFpZoneSAU InfLookupA InfLookupFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Inflate.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc).
Variables (ra t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32).
Variables (lo mid : list BvBase.byte) (sv : list word).
Variable out:bool.
#[local] Abbreviation arg := (DriverAstrWantSlotAU.address F out).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation next := (DriverAstrInfLookupFrameAU.cursor d).
#[local] Abbreviation save mem_ w := (A_wantinfWA.wi_frameA ra s0 s1 s2 s3 s4 s5 sp mem_ w).
Definition ready R' m2 nw :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ MemInvAc LR HP AI G R' (sd_pc d next) s m2 (set_pc c next) /\
  dframeA F FB lo mid sv m2 /\ dfkA FB m2 /\ presFA AI G (winArmSAU F FB) m m2 /\ save m2 nw /\
  dinv (sd_pc d next) /\ mfSA 0 d (sd_pc d next).

Definition found_ready R' m2 n :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ MemInvAc LR HP AI G R' (sd_pc d next) s m2 (set_pc c next) /\
  DriverAstrWantSlotAU.frame F FB lo mid sv out (Some n) m2 /\ dfkA FB m2 /\ presFA AI G (winArmSAU F FB) m m2 /\
  dinv (sd_pc d next) /\ mfSA 0 d (sd_pc d next).
Definition miss_state m2 (y11 y12 y13 y14 y15 y16 y17 : word) :=
  MS (mkR (wz A_wantinfWA.A_WI_RET_NEW) (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A)
     t0 t1 t2 (wz arg) s1 (wz (V_A F)) y11 y12 y13 y14 y15 y16 y17
     (wz (V_A F)) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_new_stream) fc None m2 (seg_rom psegsAUS).

Definition returned m2 pv y11 y12 y13 y14 y15 y16 y17 :=
  MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) y11 y12 y13 y14 y15 y16 y17
     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (ret_pc ra) fc None m2 (seg_rom psegsAUS).

Variable miss : DS -> Monad.M PStateA (option ZArmsGen.infh * DS).
Variable Q : (option ZArmsGen.infh * DS) -> PStateA -> ExecF.footprint -> machine_state -> Prop.
Definition after (p : option (N * handle zobj) * DS) :=
  match fst p with
  | None => miss (snd p)
  | Some (i,e) => match h_p e with
      | Some (ZO_inf z ds) => mret (Some (i,h_n e,z,ds),snd p)
      | _ => mret (None,snd p)
      end
  end.

Lemma run r s' R' ms : actx_okA F -> ac_sp F = sp + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  fpA F R -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> dinv d -> d_pc d <= d_fe d ->
  (forall R2 m2 i hn z ds y11 y12 y13 y14 y15 y16 y17,
     found_ready R2 m2 hn -> (i < 16)%N -> 0 <= hn < 2^64 -> 0 < nthN i (pws c) 0 < 2^64 ->
     nthN i (d_h d) h_empty = {| h_kind := DslZlib.K_INF; h_p := Some (ZO_inf z ds); h_n := hn |} ->
     Q (Some (i,hn,z,ds), sd_pc d next) s R2 (returned m2 (nthN i (pws c) 0) y11 y12 y13 y14 y15 y16 y17)) ->
  (forall R2 m2 (y11 y12 y13 y14 y15 y16 y17 : word), ready R2 m2 (wz 0) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R2 (miss (sd_pc d next)) s Q (miss_state m2 y11 y12 y13 y14 y15 y16 y17)) ->
  DriverAstrInfLookupAU.found F FB R d s m c arg ra t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo mid sv r s' R' ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R' (after r) s' Q ms.
Proof.
  intros ctx top fake len fp inv df fk di pc done create
      (m1 & moved1 & mono1 & saved1 & _ & _ & _ & fp' & y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & -> & rd & inv2 & bound & h & moved2 & mono2 & _).
  destruct r as [result d2]. cbn [fst snd] in *. change (d2 = sd_pc d next) in rd. subst d2.
  pose proof inv2 as (la & lb & er & _ & _ & wf & _ & _ & _ & lr & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _).
  assert (upper : d_pc d <= next <= d_fe d) by (unfold DriverAstrInfLookupFrameAU.cursor;destruct (d_pc d <? d_fe d) eqn:E;[apply Z.ltb_lt in E|];lia).
  assert (mf : mfSA 0 d (sd_pc d next)) by (pose proof (mf_reflA 0 d ltac:(lia) pc) as same;destruct same;constructor;first [assumption|exact upper]).
  assert (di2 : dinv (sd_pc d next)) by (destruct di;constructor;first [exact wf|assumption]).
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  assert (fp2 : fpA F R').
  { change (fpA G R'). eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact fp'|exact fp]. }
  assert (pack : forall nw, rw_cells psegsAUS m2 (sp + -64) [C8 nw] -> ready R' m2 nw).
  { intros nw word'. destruct (DriverAstrInfLookupFrameAU.frames F FB R d s m c ra s0 s1 s2 s3 s4 s5
      m1 m2 R' lo mid sv nw ctx top fake len inv df fk pc moved1 mono1 saved1 moved2 mono2 word' inv2) as (save' & frame' & fk' & kept).
    unfold ready. repeat first [assumption|split;[assumption|]]. }
  pose proof ctx as (_ & low & depth & height & high & _ & _ & atop & _). pose proof fp2 as (stkr & _).
  pose proof (@ATOP_lo rc) as al. unfold SAU_DS_FRAME,ARM_STACK_A in top,depth.
  assert (below : stk psegsAUS m2 (ac_lo F) (sp + -64)).
  { apply (proj1 (stk_split psegsAUS m2 (ac_lo F) (sp + -64) (ac_sp F) stack ltac:(lia))). }
  replace (ret_pc (wz A_wantinfWA.A_WI_RET_HGET)) with (wz A_wantinfWA.A_WI_RET_HGET) by (apply bv_eq;vm_compute;reflexivity).
  destruct result as [[i e]|].
  - destruct h as (idx & elem & kind & live & ptr & pos & output).
    assert (ein : In e (d_h d)) by (rewrite elem, KitFacts.nthN_nth;apply nth_In;rewrite (vw_h_len _ (di_wf _ di));clear - idx;lia).
    pose proof (DriverAstrRepAU.kinds m2 (sd_pc d next) (pws (set_pc c next)) la lb e lr ein) as (_ & kinddef & _).
    destruct (proj1 kinddef kind) as (z & ds & payload).
    assert (n_ok : 0 <= h_n e < 2^64) by (pose proof (vw_h _ (di_wf _ di)) as all;rewrite Forall_forall in all;exact (proj2 (all _ ein))).
    pose proof (pack _ output) as packed. pose proof packed as (_ & _ & _ & _ & _ & _ & saved2 & _).
    unfold after. cbn [fst snd]. rewrite payload.
    pose proof packed as (growth & fp3 & ci & driver & fk2 & keep & _ & di3 & budget).
    assert (entry:nthN i (d_h d) h_empty={|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ds);h_n:=h_n e|}).
    { rewrite <- elem. destruct e. cbn in *;subst;reflexivity. }
    unfold found_ready in done. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. destruct out.
    + destruct (DriverAstrWantSlotAU.cell F FB R' (sd_pc d next) s m2 (set_pc c next) lo mid sv ctx top fp3 ci driver) as (w & align & word' & shadow & cell_r & shadow_r).
      eapply (A_wantinfWA.wi_hitNA R' ra (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc sp (V_A F) (sp+112) (ac_lo F)); first
        [exact mi|exact below|exact saved2|solve [lia]|exact align|exact word'|exact shadow|exact cell_r|exact shadow_r|solve [apply DriverAstrWantSlotAU.range;assumption]|solve [unfold zu64;lia]|solve [eapply ExecF.rng_sub';[exact stkr|lia]]|idtac].
      { unfold shz0. rewrite A_wantinfWA.wi_nshz8 by lia. exact shadow. }
      intros m3 mu mono mi3 written _. destruct (DriverAstrWantSlotAU.write F FB R' (sd_pc d next) s m2 (set_pc c next) lo mid sv (h_n e) m3 ctx top fake len fp3 ci driver fk2 mu mono mi3 written)
        as (ci3 & drv3 & fk3 & step).
      apply done;[|exact idx|exact n_ok|lia|exact entry]. repeat first [assumption|split;[assumption|]|split;[eapply ASpPresSAU.presFA_trans;[exact keep|exact step]|]].
    + eapply (A_wantinfWA.wi_hit0A R' ra (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc sp (V_A F) 0 (ac_lo F));first
        [reflexivity|exact mi|exact below|exact saved2|solve [lia]|solve [apply DriverAstrWantSlotAU.range;assumption]|solve [unfold zu64;lia]|solve [eapply ExecF.rng_sub';[exact stkr|lia]]|idtac].
      intros _. apply done;[|exact idx|exact n_ok|lia|exact entry]. repeat first [assumption|split;[assumption|]].
  - pose proof (pack _ h) as packed. pose proof packed as (_ & _ & _ & _ & _ & _ & saved2 & _).
    unfold after. cbn [fst snd]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    eapply (A_wantinfWA.wi_missA R' (wz (ac_gp F)) (wz RATP_A) s1 s3 s4 s6 s7 s8 s9 s10 s11 FR fc sp (V_A F) arg);
      first [exact mi|exact saved2
            |solve [apply DriverAstrWantSlotAU.range;assumption]|solve [unfold zu64;lia]|solve [eapply ExecF.rng_sub';[exact stkr|lia]]|idtac].
    apply ExecF.evtF_done. apply (create R' m2 y11 y12 y13 y14 y15 y16 y17 packed).
Qed.
End Inflate.
