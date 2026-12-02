(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA RtCellsA FrameOccA FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamStringAU StreamStringModelAU StreamMessageAU StreamViewAU StreamFieldAU StreamSourceAU StreamFoldAU SerializerScalarsAU SerializerStateAU SerializerGeometryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module St:=SerializerStateAU.
Module Ge:=SerializerGeometryAU.
Module Sc:=SerializerScalarsAU.
Lemma return_even pc : pc mod 2=0 -> ret_pc(wz pc)=wz pc.
Proof.
 intro E. rewrite <- (StreamSourceAU.word_mod pc). apply ret_pc_even;[apply Z.mod_pos_bound;lia|].
 Z.div_mod_to_equations;lia.
Qed.
Section Header.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (F:actxA) (K:spconstSAU) (SPE:Z) (R:footprint)
  (st:AsanCtrl.astate) (LB:list ABase.ablock) (f:Z) (initial:word->option byte) (hdr:word) (sav:list cell)
  (FR:bvmap 5 word)(fc:bv 32)(gp s7 s8 s10:word)(pv:Z)(z:zstrm)(mp:Z).
Let SPF:=ac_sp F. Let sp:=SPF + -160. Let q:=shadow_of f. Let W:=ARM_STACK_A-160.
Let S:=SPF+SAU_S_OFF. Let L:=ac_L F. Let lo:=ac_lo F. Let BL:=fb f::LB.
Let frame:=St.frame AI L st LB R SPF f S lo W initial hdr sav.
Let cpu:=StreamFieldAU.cpu FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) s7 s8 (wz f) s10 (wz S) pv.
Variable loc:(word->option byte)->Prop.
Let P s m:= frame s m /\ loc m.
Let at_pc:=StreamFoldAU.at_pc FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) s7 s8 (wz f) s10 (wz S) pv P.
Hypothesis HSM:FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
Hypothesis FREL:FrameA.fake_release_a (AMalloc_iface.AHEAP AI).
Hypothesis FLAG:FrameFlagA.fake_flag_a AI.
Hypothesis CTX:spctx_okSAU F K SPE. Hypothesis FP:fpA F R.
Hypothesis GS:GlobShzA.glob_shz_tabA initial. Hypothesis RT:RtCellsA.rt_cellsA initial.
Hypothesis HEAP:AMalloc_iface.AHEAP AI L R st BL initial.
Hypothesis NS:Z.of_nat(cells_size sav)=104. Hypothesis AL:f mod 64=0.
Hypothesis GE:Ge.geom SPF f S lo W. Hypothesis PROT:Ge.protect L LB SPF f S lo.
Hypothesis BLOCK:StreamViewAU.obj_block LB pv.
Hypothesis POS:0<pv. Hypothesis PA:pv mod 8=0.
Hypothesis SOURCE:StreamSourceAU.fields initial pv z mp.
Hypothesis MSG:StreamMessageAU.message (zs_msg z) mp.
Hypothesis SAVE:forall s m m', frame s m -> loc m -> munch (Ge.child L SPF S lo) m m' -> FrameA.fk_keep BL m m' -> loc m'.
Local Ltac child FR0 LC :=
  intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & PR' & MU & WM & FK);
  rewrite return_even by assumption;apply evtF_done;do 17 eexists;split;[reflexivity|];
  split;[eapply St.child_step; eassumption|eapply SAVE;eassumption].
Lemma word_step acc m ret v saved t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : P acc m -> ret mod 2=0 ->
 evtF psegsAUS R (at_pc ret saved (acc++DslState.ser_u32 v))
 (cpu (wz AddrAUS.f_dsl_ser_u32) (wz ret) t0 t1 t2 (wz S) (wz v) a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intros [FR0 LC] EVEN. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR0) as PR.
 eapply evtF_cut;[eapply (Sc.u32 AI HSM FREL FLAG L st BL R S sp lo W);exact PR|]. child FR0 LC.
Qed.
Lemma string_step acc m ret saved t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : P acc m -> ret mod 2=0 ->
 evtF psegsAUS R (at_pc ret saved (acc++DslZlib.ser_msg z))
 (cpu (wz AddrAUS.f_dsl_ser_str) (wz ret) t0 t1 t2 (wz S) (wz mp) a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intros [FR0 LC] EVEN. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR0) as PR.
 destruct (StreamStringModelAU.buffer AI F K SPE R st LB f initial hdr sav CTX FP GS RT HEAP m acc z mp FR0 MSG)
    as (str & pad & PB & E & STR & SL). rewrite <-E.
 eapply evtF_cut;[eapply (StreamStringAU.string AI HSM FREL FLAG L st BL R S sp lo W) with (pad:=pad);
   first [eassumption|unfold W,ARM_STACK_A;lia]|]. child FR0 LC.
Qed.
Lemma header deflate acc m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 : P acc m ->
 evtF psegsAUS R (at_pc (StreamFieldAU.at_field deflate DataType 80) (wz (zs_data_type z))
    (acc++DslState.ser_u64 (zs_total_in z)++DslState.ser_u64 (zs_total_out z)++
        DslState.ser_u64 (zs_adler z)++DslState.ser_i64 (zs_data_type z)++DslZlib.ser_msg z))
   (cpu (wz (StreamFieldAU.at_field deflate TotalIn 0)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intros P0. assert (B:StreamViewAU.obj_block BL pv).
 { destruct BLOCK as (id & a & n & H & E);exists id,a,n;split;[right;exact H|exact E]. }
 destruct (StreamViewAU.access AI L R st BL initial pv HEAP B PA) as (MAX & RP & RS & _).
 eapply StreamFoldAU.fold with (msg:=wz mp);[apply word_step|tauto| |apply string_step|exact P0].
 intros u mm [Fm LC]. destruct Fm as [PR KP WM HD TL SV].
 destruct PR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & HA & _).
 destruct (StreamViewAU.current AI _ _ _ _ _ _ _ _ _ _ _ HA BLOCK PA SOURCE KP) as [SZ [V MC]].
 exact (conj MI (conj SZ (conj V MC))).
Qed.
End Header.
