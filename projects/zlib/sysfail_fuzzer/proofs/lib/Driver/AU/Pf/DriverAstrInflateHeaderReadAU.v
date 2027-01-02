(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderLocalKeepAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module O := HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderRetainAU DriverAstrRetainedGrantAU DriverAstrDeflateNewFrameAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderReadWalkAU HeaderAllocWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NewStreamStateA StreamAreaA A_sitesA AFpZoneSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderLocalKeepAU CoreCallsAU SAU_A54_cl BoundedReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2 BoundedRunA InflateResetBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Allocate.
 Context {rc:runConstT}.
 Variable resv:list(Z*Z).
 Local Notation ctx18:=(O.ctx18 resv).
 Local Notation st18c:=(O.st18c LR HP AI).
 Local Notation room18:=O.room18. Local Notation src18:=O.src18.
 Local Notation mZA18:=(O.mZA18 resv).
 Local Notation zas_post18:=(O.zas_post18 LR HP AI DriverAstrInflateHeaderScopeAU.pending).
 Local Notation G18:=DriverAstrInflateHeaderScopeAU.pending.
 Local Notation zab_post18:=(O.zab_post18 AI G18).
 Local Notation mBD18 := O.mBD18.
 Local Notation bd_post18 := (O.bd_post18 AI G18).
 Lemma bounded :  forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (w80 : word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)) (k : Z)
      (cap : N) (RET : Z)
      (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> G18 F FB RNG d s m sv w80 slot hn z st pv hb bl -> room18 d0 k d -> 0 <= k -> frm0 fc ->
    (cap = 256%N \/ cap = 128%N) -> (RET = extra_ret \/ RET = name_ret \/ RET = comment_ret) ->
    implMDA RNG (mBD18 cap d) s
      (fun r s' RNG' ms' => bd_post18 F FB RNG d0 k m sv w80 slot hn z st pv hb bl cap RET rcw s6 s7 s8 s9 s11
                              (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw (wz RET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (Z.of_N cap))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)).

 Proof.
  intros F FB R d0 d s m sv w80 slot hn z st pv hb bl k cap ret rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s11 t3 t4 t5 t6 fr fc
   (ctx & top & fake & len & reserved)
   (c & node & pre & tail & LBL & er & w72 & before & track & bytes & inv & origin & mapped & eh & et & eb & source
    & fp & ((lo & mid & df) & cell72 & cell80 & hncell) & fk)
   (base_room & gz & frame & di) kbound f0 limit ret_choice.
  set (LA:=pre++(node,hb-16,96)::tail) in *. set (G:=arm_ctxA F FB) in *.
  assert (closed:MemInvAc LR HP AI G R d s m c) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists LA,LBL,er).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  assert (prog:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ frame);exact (proj2 base_room)).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R d s m c ctx top fake fp closed prog)
   as (V & P & MI & PRE & ST & H16 & ATP & SEP & END & PL & SHB0 & SHV & SHP & RV & RP & VI & RS & RI & RVC & RVS & RPC & RPS & REL & WF).
  set (bs:=to_bytes (d_prog d)) in *. set (pc:=u16_pc c bs). set (val:=u16_val c bs).
  destruct (SA_A05_proof_2.cursor16_model05 HP _ _ d c REL WF) as (model & pc_range & val_range).
  fold bs pc val in model,pc_range,val_range.
  apply (O.implMDA_run18 R _ (BoundedRunA.boundedDA cap));[apply BoundedRunA.dsl_bounded_evalSA|].
  unfold BoundedRunA.boundedDA. rewrite model. cbn [fst snd]. unfold arm_regsSAU. eapply ExecF.evtF_cut.
  { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A54_cl.v_below_s1_54 F ctx top) as vb. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA F (actx_okA_site F ctx)) as vlo.
    pose proof ctx as (_ & floor & depth & _). unfold ARM_STACK_A in depth;unfold SAU_DS_FRAME in top.
    assert (depth48:ac_lo F+48<=ac_s1 F) by lia.
    assert (sep48:ac_s1 F<=V_A F \/ V_A F+VSIZE<=ac_s1 F-48) by (right;unfold VSIZE,SAU_V_SIZE in *;lia).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BoundedReadAU.bounded_read R (ac_s1 F) (V_A F) (Z.of_N cap) c bs (ac_lo F) m fr fc);first [assumption|destruct limit as [->| ->];cbn;lia]. }
  intros ms (ra & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & mu & mono & valid & vc & _).
  fold pc val in vc |- *. replace (ret_pc (wz ret)) with (wz ret) by (destruct ret_choice as [eq|[eq|eq]];subst ret;apply bv_eq;vm_compute;reflexivity).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.advance_open LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
      F FB R d s m mx c sv lo mid pc 48 LA LBL er ctx top fake len inv df fk ltac:(lia) pc_range vc mu mono valid)
      as (opened & dfx & fkx & pr).
  pose proof inv as (_ & _ & _ & _ & _ & heap0 & _). pose proof opened as (_ & _ & _ & _ & _ & heapx & _).
  pose proof ctx as (_ & low & depth & hi & ceil & _). pose proof (site) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vmrange & img & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top AI G R s LA LBL m site heap0) as vtop. change (V_A F+SAU_V_SIZE<=ATOP) in vtop.
  unfold ARM_STACK_A,SAU_DS_FRAME in *. assert (broad:munch (DriverAstrInflateHeaderLocalKeepAU.windows F) m mx).
  { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside DriverAstrInflateHeaderLocalKeepAU.windows OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.writes] in *;unfold SAU_V_SIZE in *;intuition lia. }
  assert (cells: forall off (w:word), 0<=off<=112 -> rw_cells psegsAUS m (ac_s1 F+off) [C8 w] -> rw_cells psegsAUS mx (ac_s1 F+off) [C8 w]).
  { intros off w range old;eapply rw_cells_transport;[exact old|exact mu|exact mono|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.writes disjoint_from cells_size csize];unfold SAU_V_SIZE in *;repeat split;try exact I;lia. }

  assert (subtail:incl tail LA) by (intros b i;unfold LA;apply in_or_app;right;now right).
  assert (subpre:incl (pre++[(node,hb-16,96)]) LA).
  { intros b i;apply in_app_or in i as [i|[<-|[]]];unfold LA;apply in_or_app;[now left|right;now left]. }
  pose proof (DriverAstrInflateHeaderLocalKeepAU.zeros F FB R s LA LBL m mx ctx top site heap0 broad mono _ subpre bytes) as previous.
  pose proof (DriverAstrInflateHeaderLocalKeepAU.baseline F FB R s LA LBL m mx ctx top site heap0 broad mono before (pws c) tail subtail origin mapped heapx) as old.
  apply ExecF.evtF_done. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|]. exists (val mod (Z.of_N cap+1)),fc,mx.
  split;[unfold O.ret18;do 16 eexists;reflexivity|]. split;[exact f0|]. split;[pose proof (Z.mod_pos_bound val (Z.of_N cap+1) ltac:(lia));lia|].
  split;[destruct (N.ltb_spec (DSL_BUF_MAX Lz) cap);[change (65536<cap)%N in H;lia|];rewrite N2Z.inj_mod,N2Z.inj_add,Z2N.id by lia;reflexivity|]. split;[exact valid|]. split;[exact RI|]. split.
  { exists (set_pc c pc),node,pre,tail,LBL,er,w72,before. split;[exact track|]. split;[exact previous|]. split;[exact opened|]. split;[exact old|].
    split;[exact mapped|]. split;[exact eh|]. split;[exact et|]. split;[exact eb|]. split;[exact source|]. split;[exact fp|].
    split;[exact (conj (ex_intro _ lo (ex_intro _ mid dfx)) (conj (cells 72 _ ltac:(lia) cell72) (conj (cells 80 _ ltac:(lia) cell80) (cells 112 _ ltac:(lia) hncell))))|exact fkx]. }
  split;[exact pr|]. split;[exact base_room|]. split;[exact gz|]. split;[apply InflateResetBodyA.mf_sd_pc15;assumption|].
  eapply InflateResetBodyA.dinv_sd_pc15A;[exact di|]. pose proof (vw_cur _ (di_wf _ di));lia.
 Qed.
End Allocate.
