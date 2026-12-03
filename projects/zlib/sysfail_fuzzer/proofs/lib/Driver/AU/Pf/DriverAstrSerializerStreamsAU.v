(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamAfterAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SerializerStateAU SerializerGeometryAU.
#[local] Abbreviation LIB := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation Slot F := (ac_sp F+SAU_S_OFF).
#[local] Abbreviation LB F LA LBL := (A_minvA.LBa F LA LBL).
#[local] Abbreviation WW F := (SerializerGeometryAU.writes (ac_L F) (ac_sp F) (Slot F) (ac_lo F)).
#[local] Abbreviation WO F := (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)++[(Slot F,Slot F+20)]).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorBranchAU SerializerFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamViewAU StreamStartAU StreamHeaderAU StreamPrefixAU StreamDictionaryAU StreamAfterAU StreamLocalsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Lemma inflate {rc:runConstT} :
 SAU_ser_callS.ser_stmtSAU (DriverAstrSerializationFrameAU.with_string LIB) HP AI DslZlib.K_INF (SAU_ser_callS.ser_inf_streamfSAU ZSerDI.zser_infS).
Proof.
 intros F K SPE R d st c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m0
   CTX FP (LA & LBL & errv & MO) DI PS0 S_ZERO HI NTH SF ESP EGP ETP RA A0 A1 A2 A3 FC.
 destruct o as [bytes|bytes|z zs|z zs|g|fd];cbn [SAU_ser_callS.ser_inf_streamfSAU] in SF;try discriminate;injection SF as <-.
 change (A_minvA.MemInvAo (DriverAstrSerializationFrameAU.with_string LIB) HP AI F R d st m0 c LA LBL errv) in MO.
    apply (proj1 (DriverAstrSerializationFrameAU.opened LIB _ _ F _ d st m0 c LA LBL errv)) in MO.
    destruct MO as [MO buffer]. subst sp gp tp a0 a1 a2 a3. change DslZlib.K_INF with 4 in *.
 eapply evtF_cut.
 { eapply SerializerSetupAU.dispatch with (AI:=AI)(librep:=LIB)(hp:=HP)(kind:=4)(LA:=LA)(LBL:=LBL)(errv:=errv)(K:=K)(SPE:=SPE);
   first [eassumption|exact LibRepFullA.lib_lawsA_full|solve [CoreCallsAU.note_laws]|lia]. }
 intros ? (me & md & f & hdr & tag & b10 & b24 & err0 & ra' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & PRE & WMIN & SPS & LO & F64 & FB0 & FBE & RF & RQ & HDR & TAIL & SAV & NSAV & MP & _ & _ & _ & _ & KP0 & WM0 & LR & RT & _ & GS & STORAGE & ZE & ME).
 set (save:=A_serfrSAU.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) in *.
 destruct (SerializerGeometryAU.geometry AI (ac_L F) (psa_m st) (LB F LA LBL) R (ac_sp F) f (Slot F) (ac_lo F) (ARM_STACK_A-160) md PRE WMIN SPS LO F64 FB0 FBE) as (GE & PROT).
 destruct (StreamViewAU.from_inflate F md d (pws c) LA LBL i z zs n LR HI NTH) as (mp & ha & OBJ & REP & MSG & SOURCE & POS & PA).
 set (pv:=DslBytes.nthN i (pws c) 0) in *. pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & _).
 assert (PH:0<pv<2^64).
 { destruct OBJ as (id & aa & nn & OB & LO0 & HI0). pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP (or_intror OB)) as (_ & _ & TOP).
   change (aa+nn<=ATOP) in TOP. pose proof (@ATOP_hi rc);lia. }
 eapply evtF_cut.
 { eapply StreamStartAU.inflate with (AI:=AI)(L:=ac_L F)(st:=psa_m st)(LB:=LB F LA LBL)(d:=d)(lo:=ac_lo F)(W:=ARM_STACK_A-160)(hdr:=hdr)(sav:=save);
   first [eassumption|solve [CoreCallsAU.note_laws]|eapply SerializerStateAU.start;eassumption]. }
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mh & -> & FH & LC).
 eapply evtF_cut.
 { eapply StreamHeaderAU.header with (AI:=AI)(F:=F)(K:=K)(SPE:=SPE)(mp:=mp)(z:=z)(LB:=LB F LA LBL)(loc:=fun m=>StreamLocalsAU.live false f m 0 0 0)(initial:=md)(hdr:=hdr)(sav:=save)(deflate:=false);
   first [eassumption|solve [CoreCallsAU.note_laws]|solve [split;eassumption]|intros u mm mm' Fr Loc MU FK;eapply StreamLocalsAU.through_call;eassumption]. }
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m1 & -> & F1 & L1).
 eapply evtF_cut.
 { eapply StreamPrefixAU.inflate with (AI:=AI)(F:=F)(K:=K)(SPE:=SPE)(d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(hdr:=hdr)(sav:=save)(m0:=m0)(md:=md)(slot:=i)(z:=z)(hn:=n)(ist:=zs);
   first [exact NTH|exact F1|exact L1|eassumption|solve [CoreCallsAU.note_laws]]. }
 intros ? (fc1 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & u7 & y28 & y29 & y30 & y31 & sv & m2 & p & b & -> & FC1 & FM2 & LM2).
 pose proof (StreamDictionaryAU.inflate AI F K SPE R d st c LA LBL errv f m0 md hdr save FR fc1 (wz(addr!(AddrAUS.f_dsl_serialize+0x324))) (wz(ac_gp F)) y5 y6 y7 (wz(ac_sp F)) (wz(ac_sp F + -160)) u3 u4 u5 u6 u7 (wz(shadow_of f)) (wz f) (wz(Slot F)) (wz pv) sv (wz(f+176)) s8 (wz f) s10 (wz SHB) y28 y29 y30 y31 CTX FP MO KP0 WM0 F64 GE ltac:(reflexivity) FC1 i z n HI RF RQ STORAGE zs _ m2 p b NTH FM2 LM2) as D.
 destruct (InflateApi2.inflateGetDictionary_m zs) as [v bs] eqn:EQ. eapply evtF_cut;[exact D|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m3 & -> & FC2 & OUT).
 rewrite ret_pc_even by (vm_compute;easy).
 unfold ZSerDI.zser_infS,ZSerPub.ser_inf_pub,ZSerPub.ser_zhead,DslState.ser_tag. rewrite EQ.
 eapply evtF_mono.
 { eapply DriverAstrStreamAfterAU.finish with (F:=F)(K:=K)(SPE:=SPE)(m0:=m0)(me:=me)(md:=md)(m:=m2)(d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(hdr:=hdr)(df:=false)(p:=p)(b:=b)(bs:=bs);
   first [exact FM2|exact LM2|exact FC2|exact OUT|eassumption]. }
 intros ms Z. repeat rewrite app_assoc in Z|-*. exact Z.
Qed.
Lemma deflate {rc:runConstT} :
 SAU_ser_callS.ser_stmtSAU (DriverAstrSerializationFrameAU.with_string LIB) HP AI DslZlib.K_DEF (SAU_ser_callS.ser_def_streamfSAU ZSerDI.zser_defS).
Proof.
 intros F K SPE R d st c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m0
   CTX FP (LA & LBL & errv & MO) DI PS0 S_ZERO HI NTH SF ESP EGP ETP RA A0 A1 A2 A3 FC.
 destruct o as [bytes|bytes|z zs|z zs|g|fd];cbn [SAU_ser_callS.ser_def_streamfSAU] in SF;try discriminate;injection SF as <-.
 change (A_minvA.MemInvAo (DriverAstrSerializationFrameAU.with_string LIB) HP AI F R d st m0 c LA LBL errv) in MO.
    apply (proj1 (DriverAstrSerializationFrameAU.opened LIB _ _ F _ d st m0 c LA LBL errv)) in MO.
    destruct MO as [MO buffer]. subst sp gp tp a0 a1 a2 a3. change DslZlib.K_DEF with 3 in *.
 eapply evtF_cut.
 { eapply SerializerSetupAU.dispatch with (AI:=AI)(librep:=LIB)(hp:=HP)(kind:=3)(LA:=LA)(LBL:=LBL)(errv:=errv)(K:=K)(SPE:=SPE);
   first [eassumption|exact LibRepFullA.lib_lawsA_full|solve [CoreCallsAU.note_laws]|lia]. }
 intros ? (me & md & f & hdr & tag & b10 & b24 & err0 & ra' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & PRE & WMIN & SPS & LO & F64 & FB0 & FBE & RF & RQ & HDR & TAIL & SAV & NSAV & MP & _ & _ & _ & _ & KP0 & WM0 & LR & RT & _ & GS & STORAGE & ZE & ME).
 set (save:=A_serfrSAU.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) in *.
 destruct (SerializerGeometryAU.geometry AI (ac_L F) (psa_m st) (LB F LA LBL) R (ac_sp F) f (Slot F) (ac_lo F) (ARM_STACK_A-160) md PRE WMIN SPS LO F64 FB0 FBE) as (GE & PROT).
 destruct (StreamViewAU.from_deflate F md d (pws c) LA LBL i z zs n LR HI NTH) as (mp & ha & OBJ & REP & MSG & SOURCE & POS & PA).
 set (pv:=DslBytes.nthN i (pws c) 0) in *. pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & _).
 assert (PH:0<pv<2^64).
 { destruct OBJ as (id & aa & nn & OB & LO0 & HI0). pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP (or_intror OB)) as (_ & _ & TOP).
   change (aa+nn<=ATOP) in TOP. pose proof (@ATOP_hi rc);lia. }
 eapply evtF_cut.
 { eapply StreamStartAU.deflate with (AI:=AI)(L:=ac_L F)(st:=psa_m st)(LB:=LB F LA LBL)(d:=d)(lo:=ac_lo F)(W:=ARM_STACK_A-160)(hdr:=hdr)(sav:=save);
   first [eassumption|solve [CoreCallsAU.note_laws]|eapply SerializerStateAU.start;eassumption]. }
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mh & -> & FH & LC).
 eapply evtF_cut.
 { eapply StreamHeaderAU.header with (AI:=AI)(F:=F)(K:=K)(SPE:=SPE)(mp:=mp)(z:=z)(LB:=LB F LA LBL)(loc:=fun m=>StreamLocalsAU.live true f m 0 0 0)(initial:=md)(hdr:=hdr)(sav:=save)(deflate:=true);
   first [eassumption|solve [CoreCallsAU.note_laws]|solve [split;eassumption]|intros u mm mm' Fr Loc MU FK;eapply StreamLocalsAU.through_call;eassumption]. }
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m1 & -> & F1 & L1).
 eapply evtF_cut.
 { eapply StreamPrefixAU.deflate with (AI:=AI)(F:=F)(K:=K)(SPE:=SPE)(d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(hdr:=hdr)(sav:=save)(m0:=m0)(md:=md)(slot:=i)(z:=z)(hn:=n)(ds:=zs);
   first [exact NTH|exact F1|exact L1|eassumption|solve [CoreCallsAU.note_laws]]. }
 intros ? (fc1 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & u7 & y28 & y29 & y30 & y31 & sv & m2 & p & b & -> & FC1 & FM2 & LM2).
 pose proof (StreamDictionaryAU.deflate AI F K SPE R d st c LA LBL errv f m0 md hdr save FR fc1 (wz(addr!(AddrAUS.f_dsl_serialize+0x52c))) (wz(ac_gp F)) y5 y6 y7 (wz(ac_sp F)) (wz(ac_sp F + -160)) u3 u4 u5 u6 u7 (wz(shadow_of f)) (wz f) (wz(Slot F)) (wz pv) sv (wz(f+160)) (wz(f+144)) (wz f) (wz(f+128)) (wz SHB) y28 y29 y30 y31 CTX FP MO KP0 WM0 F64 GE ltac:(reflexivity) FC1 i z n HI RF RQ STORAGE zs _ m2 p b NTH FM2 LM2) as D.
 destruct (DeflateApi2.deflateGetDictionary_m zs) as [v bs] eqn:EQ. eapply evtF_cut;[exact D|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m3 & -> & FC2 & OUT).
 rewrite ret_pc_even by (vm_compute;easy).
 unfold ZSerDI.zser_defS,ZSerPub.ser_def_pub,ZSerPub.ser_zhead,DslState.ser_tag. rewrite EQ.
 eapply evtF_mono.
 { eapply DriverAstrStreamAfterAU.finish with (F:=F)(K:=K)(SPE:=SPE)(m0:=m0)(me:=me)(md:=md)(m:=m2)(d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(hdr:=hdr)(df:=true)(p:=p)(b:=b)(bs:=bs);
   first [exact FM2|exact LM2|exact FC2|exact OUT|eassumption]. }
 intros ms Z. repeat rewrite app_assoc in Z|-*. exact Z.
Qed.
