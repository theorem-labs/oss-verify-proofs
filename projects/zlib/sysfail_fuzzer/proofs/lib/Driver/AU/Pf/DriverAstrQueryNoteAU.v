(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmNoteRetSA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU QueryWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A21_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
Import ListNotations.
Local Open Scope Z_scope.
Module W:=QueryWalkA.
Module N:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Definition line:=S_A21_proof.query_lineS.
Section Note.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (lo mid:list BvBase.byte) (sv:list word).
Variables (v:Z) (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation VM:=(wz (V_A F)).
#[local] Abbreviation s11:=(wz (V_A F)).
Definition result (val:unit*DS) s' R' ms:=A.fpk (ac_L F) R R' /\
 exists m' fc' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr',
   ms=W.state F FB m' y5 y6 y7 y13 y14 y15 y16 y17 s6 s7 s8 s9 s10 y28 y29 y30 y31 fr' fc' (wz v) (wz W.note) y10 y11 y12 (ret_pc (wz W.note)) /\
   frm0 fc' /\ MemInvA DriverAstrRepAU.rep HP AI G R' (snd val) s' m' /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\
   presFA AI G (winArmSAU F FB) m m' /\ mfSA 1 d (snd val).
Theorem call : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc DriverAstrRepAU.rep HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> d_pc d<=d_fe d ->
  d_out_bytes d+239<2^63 -> -2^63<=v<2^63 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (znote psa_so set_so_psa (line v) d) s result
   (W.state F FB m t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc (wz v) (wz W.note) VM (wz W.fmt) (wz v) (wz AddrAUS.f_dsl_note)).
Proof.
 intros ctx top fake len fp inv frame fk pc room value f0.
 destruct (arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
 pose proof ctx as (align & floor & depth & height & ceil & _). pose proof (@ATOP_lo rc).
 unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
 unfold W.state,arm_regsSAU. eapply I.implMDA_mono.
 { eapply (DriverAstrCallsAU.note G R d s m c S_A21_proof.FMT_inf_query_markS (line v) [PA_li v] W.fmt (ac_s1 F) []);
    [exact site|exact fp|exact inv|exact free0|exact free3| | | | | | | | | | |exact room|exact f0].
   - change (ac_sp F - ARM_STACK_A + N.NOTE_STACK_A <= ac_s1 F). unfold ARM_STACK_A,N.NOTE_STACK_A;lia.
   - change (ac_s1 F + 8*0 <= ac_sp F-32);lia.
   - Z.div_mod_to_equations;lia.
   - apply Mem.bytes_at_nil;lia.
   - vm_compute;reflexivity.
   - cbn [N.args_staticA N.arg_staticA app]. split;[split;[exact value|reflexivity]|exact I].
   - apply S_A21_proof.line_inf_query_markS;exact value.
   - vm_compute;reflexivity.
   - apply S_A21_proof.query_lineS_len.
   - apply S_A21_proof.query_lineS_bytes. }
 intros [u dx] sx Rx msx (grow & post). split;[exact grow|].
 destruct (ArmNoteRetSA.arm_note_retSA DriverAstrRepAU.rep HP AI F FB R Rx d c (line v) m lo mid sv (wz W.note) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB))
    (wz FB) (wz v) s6 s7 s8 s9 s10 s11 (u,dx) sx msx ctx top fake fp grow len frame fk post) as
   (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fc' & mx & -> & f0' & eq & ci & df & dk & keep & _).
 exists mx,fc',y5,y6,y7,y10,y11,y12,y13,y14,y15,y16,y17,y28,y29,y30,y31,fr'. split;[reflexivity|]. split;[exact f0'|].
 split;[eexists;exact ci|]. split;[exact df|]. split;[exact dk|]. split;[exact keep|].
 cbn [snd] in eq |- *. rewrite eq. apply ArmNoteRetSA.mf_vnoteA;unfold line;pose proof (S_A21_proof.query_lineS_len v);lia.
Qed.
End Note.
