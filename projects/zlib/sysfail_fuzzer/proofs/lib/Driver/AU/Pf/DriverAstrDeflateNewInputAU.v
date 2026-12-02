(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU DriverAstrDeflateNewStateAU DriverAstrFlagAU DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU DriverAstrDeflateNewStateAU DriverAstrInputAU DriverAstrFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA QueryStackAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem Step.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewOperands.
Module O:=DeflateNewOperands.
Module H:=DriverAstrDeflateNewStateAU. Module Slots:=DriverAstrDeflateNewSpillAU.
Section Inputs.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d0:DS) (s:PStateA) (m0:mem) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
Definition stage d m c :=
 Slots.state F FB R d s m c sv /\ dinv d /\ H.history F FB R d0 m0 0 R d m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m.
Definition above m mx := forall B cs, sp<=B -> rw_cells psegsAUS m B cs -> rw_cells psegsAUS mx B cs.
Lemma store d m c off v :
 Slots.ctx F FB sv -> stage d m c -> 0<=off<=88 ->
 let a:=sp+off in let mx:=write_to_mem m (wa a) (le8 v) in
 stage d mx c /\ rw_cells psegsAUS mx a [C8 v] /\
 (forall B w, B+8<=a \/ a+8<=B -> rw_cells psegsAUS m B [C8 w] -> rw_cells psegsAUS mx B [C8 w]).
Proof.
 intros ctx (st & di & hist & kit) ofs. cbv zeta.
 destruct (Slots.store F FB R d s m c sv off v ctx st ofs) as (st' & pres & cell & mu & wm).
 pose proof st' as (_ & inv & _).
 split;[|split;[exact cell|intros B w sep old;eapply rw_cells_transport;[exact old|exact mu|exact wm|cbn [disjoint_from cells_size csize];split;[exact sep|exact I]]]].
 split;[exact st'|]. split;[exact di|]. split.
 - eapply (H.grow F FB R d0 m0 0 0 R d m R d _);[exact hist|apply H.Zone.fpk_refl|exact pres|apply mf_reflA;pose proof (vw_cur _ (di_wf _ di));lia|lia|lia].
 - eapply H.keep_kit;[exact kit|exact pres|exact inv].
Qed.
Variables (d:DS) (m:mem) (c:vmc) (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation bs := (to_bytes (d_prog d)).
#[local] Abbreviation machine pc v m' y1 y5 y11 y12 y13 y14 y15 y16 y17 :=
 (MS (mkR y1 (wz sp) x3 x4 y5 x6 x7 x8 x9 (wz v) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR pc fc None m' (seg_rom psegsAUS)).
Lemma byte (Q:machine_state->Prop) :
 Slots.ctx F FB sv -> stage d m c -> arm_roomA d0 ->
 (forall mx y1 y11 y12 y13 y14 y15 y16 y17,
  stage (sd_pc d (U_u8.u8_pc c)) mx (set_pc c (U_u8.u8_pc c)) -> above m mx ->
  ExecF.evtF psegsAUS R Q (machine (ret_pc ra) (U_u8.u8_val c bs) mx y1 x5 y11 y12 y13 y14 y15 y16 y17)) ->
 ExecF.evtF psegsAUS R Q (machine (wz AddrAUS.f_dsl_u8) (V_A F) m ra x5 x11 x12 x13 x14 x15 x16 x17).
Proof.
 intros (ok & top & fake & len) ((fp & inv & (lo & mid & df) & fk) & di & h & kit) room done.
 destruct (H.room F FB R d0 m0 0 R d m h room ltac:(lia)) as (live & _).
 eapply ExecF.evtF_cut;[eapply (DriverAstrInputAU.read_frame false F FB R d s m c sv lo mid);eassumption|].
 intros ms (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & mx & -> & bound & range & inv' & df' & fk' & saved & pres).
 destruct (H.advance d (U_u8.u8_pc c) di bound) as (di' & mf).
 eapply done;[|exact saved]. split;[unfold Slots.state;split;[exact fp|];split;[exact inv'|];split;[now exists lo,mid|exact fk']|].
 split;[exact di'|]. split;[eapply (H.grow F FB R d0 m0 0 0);[exact h|apply H.Zone.fpk_refl|exact pres|exact mf|lia|lia]|].
 eapply H.keep_kit;[exact kit|exact pres|exact inv'].
Qed.
Lemma flag (Q:machine_state->Prop) :
 Slots.ctx F FB sv -> stage d m c -> arm_roomA d0 ->
 (forall mx y1 y5 y11 y12 y13 y14 y15 y16 y17,
  stage (snd (FlagModel.flagD d)) mx (dsl_flag_spec_r2.flag_vmc c bs) -> above m mx ->
  ExecF.evtF psegsAUS R Q (machine (ret_pc ra) (Z.b2z (fst (FlagModel.flagD d))) mx y1 y5 y11 y12 y13 y14 y15 y16 y17)) ->
 ExecF.evtF psegsAUS R Q (machine (wz AddrAUS.f_dsl_flag) (V_A F) m ra x5 x11 x12 x13 x14 x15 x16 x17).
Proof.
 intros (ok & top & fake & len) ((fp & inv & (lo & mid & df) & fk) & di & h & kit) room done.
 destruct (H.room F FB R d0 m0 0 R d m h room ltac:(lia)) as (live & _).
 eapply ExecF.evtF_cut;[eapply (DriverAstrFlagAU.call F FB R d s m c sv lo mid FR fc);eassumption|].
 intros ms (y1 & y5 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & mx & -> & inv' & df' & fk' & pres & mu & wm).
 eapply done.
 - split;[unfold Slots.state;split;[exact fp|];split;[exact inv'|];split;[now exists lo,mid|exact fk']|].
   split;[now apply FlagModel.flagD_dinv|]. split.
   + eapply (H.grow F FB R d0 m0 0 0);[exact h|apply H.Zone.fpk_refl|exact pres|apply FlagModel.flagD_mf;pose proof (vw_cur _ (di_wf _ di));lia|lia|lia].
   + eapply H.keep_kit;[exact kit|exact pres|exact inv'].
 - intros B cs bound cells. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA F (actx_okA_site F ok)) as vl. pose proof ok as (_ & _ & depth & _).
   eapply rw_cells_transport;[exact cells|exact mu|exact wm|].
   cbn [DriverAstrFlagAU.changes disjoint_from];unfold SAU_V_SIZE,ARM_STACK_A,SAU_DS_FRAME in *;repeat split;try exact I;lia.
Qed.
End Inputs.
Section Inputs.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d0:DS) (s:PStateA) (m0:mem) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
Variables (d:DS) (m:mem) (c:vmc) (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation bs := (to_bytes (d_prog d)).
#[local] Abbreviation machine pc v m' y1 y5 y11 y12 y13 y14 y15 y16 y17 :=
 (MS (mkR y1 (wz sp) x3 x4 y5 x6 x7 x8 x9 (wz v) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR pc fc None m' (seg_rom psegsAUS)).
Lemma byte_at n (Q:machine_state->Prop) :
 let cur:=O.after n c in let dcur:=sd_pc d (mv_pc cur) in let next:=O.after (S n) c in
 Slots.ctx F FB sv -> stage F FB R d0 s m0 sv dcur m cur -> arm_roomA d0 ->
 (forall mx y1 y11 y12 y13 y14 y15 y16 y17,
  stage F FB R d0 s m0 sv (sd_pc d (mv_pc next)) mx next -> above F m mx ->
  ExecF.evtF psegsAUS R Q (machine (ret_pc ra) (O.value n c bs) mx y1 x5 y11 y12 y13 y14 y15 y16 y17)) ->
 ExecF.evtF psegsAUS R Q (machine (wz AddrAUS.f_dsl_u8) (V_A F) m ra x5 x11 x12 x13 x14 x15 x16 x17).
Proof.
 cbv zeta. intros ctx current room k.
 eapply (byte F FB R d0 s m0 sv (sd_pc d (mv_pc (O.after n c))) m (O.after n c));[exact ctx|exact current|exact room|].
 intros mx y1 y11 y12 y13 y14 y15 y16 y17 step kept. eapply k;[exact step|exact kept].
Qed.
End Inputs.
