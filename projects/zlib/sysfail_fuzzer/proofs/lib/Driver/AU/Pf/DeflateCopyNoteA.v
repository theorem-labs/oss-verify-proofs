(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A12_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS InfNoteA AFpZoneSAU InitCallerFrames14A ArmFrameKitSA ArmNoteRetSA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf Require P_A23_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A_copyL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.

Module N:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module P:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Section NewNote.
Context {rc:runConstT}.
Variable rep:mem->DS->list Z->list(aptrA*Z*Z)->list(aptrA*Z*Z)->Prop.
Variables (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(sv:list word)(lo mid:list BvBase.byte).
Variables (rcval:Z)(hw:word)(ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
Let line:=A_copyL.copy_line (DslBytes.s "def_copy rc="%string) rcval.
Let after:=N.vnote_dA true line d.
Let cell:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)).
Definition post (r:unit*DS) (s':PStateA)(R':footprint)(ms':machine_state):=
 P.fpk (ac_L F) R R' /\ snd r=after /\ exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' m',
 ms'=MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
 fr' (MState.ret_pc ra) fc' None m' (seg_rom psegsAUS) /\ frm0 fc' /\ fpA F R' /\ MemInvAc rep HP AI G R' after s' m' cell /\
 dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m' /\ dinv after /\ ArmKitPA.mfSA 1 d after /\
 rw_cells psegsAUS m' (sp+112) [C8 hw].
Theorem call :
 N.note_siteA_stmt rep HP AI -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> List.length sv=13%nat ->
 fpA F R -> MemInvAc rep HP AI G R d s m c -> dinv d -> dframeA F FB lo mid sv m -> dfkA FB m ->
 d_out_bytes d+239<2^63 -> frm0 fc -> rw_cells psegsAUS m (sp+112) [C8 hw] -> -2^31<=rcval<2^31 ->
 implMDA R (znote psa_so set_so_psa line d) s post
 (MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz(V_A F)) (wz SAU12_FMT) (wz rcval) a3 a4
 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
 intros write ctx top fake len fp inv di frame fk room f0 out vr.
 pose proof (ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
 pose proof ctx as (align & floor & depth & h & ceiling & _). pose proof top as top';unfold ARM_STACK_A,SAU_DS_FRAME in depth,top'.
 pose proof (@ATOP_lo rc). pose proof (P_A23_lib.copy_line_lenO (DslBytes.s "def_copy rc="%string) rcval ltac:(vm_compute;intuition congruence)) as limit.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (write G R d s m c ZF_def_copy_rc line [PA_i rcval] SAU12_FMT sp []);
   [exact site|exact fp|exact inv|exact free0|exact free3| | | | | | | | |exact limit|apply P_A23_lib.copy_line_bytesO;repeat constructor;lia|exact room|exact f0].
   + change (ac_sp F-ARM_STACK_A+N.NOTE_STACK_A<=sp);unfold ARM_STACK_A,N.NOTE_STACK_A;lia.
   + change (sp+8*0<=ac_sp F-32);lia.
   + Z.div_mod_to_equations;lia.
   + apply Mem.bytes_at_nil;lia.
   + vm_compute;reflexivity.
   + cbn [N.args_staticA app]. split;[apply SA_A15_lib.arg_i_ofSA;exact vr|exact I].
   + apply A_copyL.zline_def_copy;assumption.
   + vm_compute;reflexivity.
 - intros r s' R' ms' (grow & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & m' & -> & f0' & next & inv' & pr & mu & mono & above).
   rewrite next in inv'. pose proof inv as (la & lb & er & opened).
   assert (saved:InitCallerFrames14A.above F m m').
   { intros B cs low high src. eapply A_hinsPfA.rw_cells_agreeA;[exact src|]. intros a ha;apply above;lia. }
   destruct (InitCallerFrames14A.keep F FB R d s m m' c la lb er lo mid sv rep ctx top fake len opened saved pr frame fk) as (df' & fk' & kept).
   assert (fp':fpA F R') by (change (fpA G R');eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grow|exact fp]).
   pose proof (vw_cur _ (di_wf _ di)) as cur. assert (valid:dinv after) by (unfold after;apply ArmNoteRetSA.dinv_vnoteA;[unfold line;lia|exact room|exact di]).
   assert (progress:ArmKitPA.mfSA 1 d after) by (unfold after;apply ArmNoteRetSA.mf_vnoteA;unfold line;lia).
   assert (out':rw_cells psegsAUS m' (sp+112) [C8 hw]) by (apply saved;[lia|change (sp+112+8<=2^47);lia|exact out]).
   split;[exact grow|]. split;[exact next|]. do 18 eexists. split;[reflexivity|].
   exact (conj f0' (conj fp' (conj inv' (conj df' (conj fk' (conj kept (conj valid (conj progress out')))))))).
Qed.
End NewNote.
