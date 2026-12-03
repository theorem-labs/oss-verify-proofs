(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamMessageAU SerializerGzipModelAU SerializerGzipReturnAU SerializerGeometryAU SerializerStateAU SerializerSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serStrA A_serKeptA ShzArithA A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA RtCellsA CalleeI6a RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Section String.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (F:actxA) (K:spconstSAU) (SPE:Z) (R:footprint)
  (st:AsanCtrl.astate) (LB:list ABase.ablock) (f:Z) (md:word->option byte) (hdr:word) (sav:list cell).
Let sp:= ac_sp F + -160.
Let W:=ARM_STACK_A-160.
Let S:=ac_sp F+SAU_S_OFF.
Let writes:=SerializerGeometryAU.writes (ac_L F) (ac_sp F) S (ac_lo F).
Let frm:=SerializerStateAU.frame AI (ac_L F) st LB R (ac_sp F) f S (ac_lo F) W md hdr sav.
Hypothesis CTX:spctx_okSAU F K SPE.
Hypothesis FP:fpA F R.
Hypothesis GLOB:GlobShzA.glob_shz_tabA md.
Hypothesis RT:RtCellsA.rt_cellsA md.
Hypothesis HEAP:AMalloc_iface.AHEAP AI (ac_L F) R st (fb f::LB) md.

Lemma current_globals m : munch writes md m -> wmono psegsAUS md m -> GlobShzA.glob_shz_tabA m.
Proof.
  intros MU WM. destruct GLOB as (G & W1 & W2 & W3). split.
  - apply Forall_forall; intros row IN. pose proof GlobShzA.asan_globals_rowsA as B.
    rewrite Forall_forall in G,B. destruct (B _ IN) as (RL & RH & _ & N).
    destruct (G _ IN) as [REL|Z0]; [left;exact REL|right].
    eapply A_uwbodyFS.shz_munch; [lia|exact N|exact Z0|exact MU|].
    pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FK & _).
    pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
    unfold writes,SerializerGeometryAU.writes,SerializerGeometryAU.child,A_vnvA.vnv_entW,S.
    cbn [app disjoint_from]. rewrite ?ShzArithA.nshz_val by lia.
    pose proof (eq_refl : AddrAUS.img_hi mod 8 = 0).
    unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,ARM_STACK_A,SAU_S_OFF in *.
    rewrite !ShzArithA.shadow_of_div in *. unfold SHB in *. repeat split;try exact I;Z.div_mod_to_equations;lia.
  - split; [exact (wr_at_transport psegsAUS md m _ _ W1 WM)|].
    split; [exact (wr_at_transport psegsAUS md m _ _ W2 WM)|exact (wr_at_transport psegsAUS md m _ _ W3 WM)].
Qed.

Lemma buffer m acc z p : frm acc m -> StreamMessageAU.message (ZIface.zs_msg z) p ->
 exists str pad, 0<=p<2^64 /\ DslState.ser_str (if p=?0 then None else Some(map bv_unsigned str))=DslZlib.ser_msg z /\
 (p<>0 -> p+Z.of_nat(length str)+1+Z.of_nat(length pad)<=ac_lo F /\
   (p+Z.of_nat(length str)+1+Z.of_nat(length pad)<=SHB \/ HIGHMEM_LO<=p) /\
   A_serKeptA.ser_inblkA (fb f::LB) p (Z.of_nat(length str)+1) /\ bytes_at psegsAUS m p (str++[Z_to_bv 8 0])) /\
 (p<>0 -> A_serStrA.strlen_okA R m (sp-32) p str pad).
Proof.
 intros [PRE KP WM HD TL SV] [[N ->]|[N LIT]].
 - exists [],[]. unfold DslZlib.ser_msg. rewrite N,Z.eqb_refl. split;[lia|]. split;[reflexivity|]. split;congruence.
 - destruct (StreamMessageAU.decode _ _ LIT) as (P0 & RO & ROW & NR & HI & SH).
   pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & LA & _ & _ & _ & _ & ST & MI & _ & _ & _ & HA & _ & _ & _ & SZ & _).
   pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as M.
   destruct (@SerializerGzipModelAU.gz_static_chars rc F R m (fb f::LB) p _ FP LA MI (current_globals _ M WM) RO ROW NR HI SH) as (pad & CH).
   set (str:=GzStateP.zbytes (ZApiMisc.zmsg (ZIface.zs_msg z))) in *.
   exists str,pad. destruct CH as (PB & LEN & BAND & IMG & IN & BY & REM).
   split;[lia|]. split.
   + unfold DslZlib.ser_msg,str. rewrite (proj2(Z.eqb_neq _ _) N),(proj2(Z.eqb_neq p 0) ltac:(lia)).
     rewrite ser_gz_siteSU_proof.zbytes_unsigned;[reflexivity|].
     destruct (RoLitSAU.ro_lit_of_b _ _ RO) as (_ & _ & B).
     eapply Forall_impl;[|exact B]. cbn. intros a H;lia.
   + split.
     * intros _. split;[exact LEN|]. split;[exact BAND|]. split;[exact IN|].
       change (bytes_at psegsAUS m p (str ++ [Z_to_bv 8 0] ++ pad)) in BY.
       rewrite app_assoc in BY. apply bytes_at_app in BY. exact (proj1 BY).
     * intros _. replace (sp-32) with (ac_sp F-192) by (unfold sp;lia).
       eapply SerializerGzipModelAU.gz_chars_strlen; [exact CTX|exact FP|exact MI|exact ST|exact SZ| | |].
       -- eapply RtCellsHeapA.rt_cellsA_heap;[exact HEAP|exact HA|exact RT].
       -- eapply SerializerSetupAU.real_slots;exact HA.
       -- unfold SerializerGzipModelAU.gz_chars;repeat (split;[eassumption|]);eassumption.
Qed.
End String.
