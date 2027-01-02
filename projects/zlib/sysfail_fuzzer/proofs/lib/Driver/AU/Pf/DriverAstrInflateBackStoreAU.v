(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackOperandsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA ArmFrameKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackOperandsAU SAU_A16_sites.
Import ListNotations.
Local Open Scope Z_scope.
Module Back := DriverAstrInflateBackFrameAU.
Module LocalState := DriverAstrInflateBackLocalStateAU.
Module Operand := DriverAstrInflateBackOperandsAU.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Definition local_memory fb (m m':word -> option byte) x :=
 if (fb+544 <=? bv_unsigned x) && (bv_unsigned x <? fb+736) then m' x else m x.
Lemma local_inside fb m m' x : fb+544<=bv_unsigned x<fb+736 -> local_memory fb m m' x=m' x.
Proof. intros [lo hi]. apply Z.leb_le in lo;apply Z.ltb_lt in hi. unfold local_memory;rewrite lo,hi;reflexivity. Qed.
Lemma local_outside fb m m' x : bv_unsigned x<fb+544 \/ fb+736<=bv_unsigned x -> local_memory fb m m' x=m x.
Proof. intros [lo|hi];unfold local_memory.
 - apply Z.leb_gt in lo;rewrite lo;reflexivity.
 - apply Z.ltb_ge in hi;rewrite hi,Bool.andb_false_r;reflexivity.
Qed.
Lemma split_writes (F:actxA) (fb:Z) m m' cl' :
 cells_size cl'=192%nat -> mem_inv psegsAUS m ->
 munch [(ac_s1 F-2224,ac_s1 F);(fb+544,fb+736)] m m' ->
 wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rw_cells psegsAUS m' (fb+544) cl' ->
 let mid:=local_memory fb m m' in
 munch [(fb+544,fb+736)] m mid /\ munch [(ac_s1 F-2224,ac_s1 F)] mid m' /\
 wmono psegsAUS m mid /\ wmono psegsAUS mid m' /\ mem_inv psegsAUS mid /\
 rw_cells psegsAUS mid (fb+544) cl'.
Proof.
 intros size oldmi mu wm mi cells mid.
 assert (local_mu : munch [(fb+544,fb+736)] m mid).
 { intros x away;apply local_outside;cbn [outside] in away;intuition lia. }
 assert (stack_mu : munch [(ac_s1 F-2224,ac_s1 F)] mid m').
 { intros x away. unfold mid. destruct (Z_lt_ge_dec (bv_unsigned x) (fb+544)) as [left|left];
     destruct (Z_lt_ge_dec (bv_unsigned x) (fb+736)) as [right|right].
   all: first [symmetry;apply local_inside;lia|rewrite (local_outside fb m m' x ltac:(lia));apply mu;cbn [outside] in *;intuition lia]. }
 assert (mid_inv:mem_inv psegsAUS mid).
 { intros x b found;unfold mid,local_memory in found. destruct ((fb+544 <=? bv_unsigned x) && (bv_unsigned x <? fb+736));[apply (mi x b)|apply (oldmi x b)];exact found. }
 assert (wm_parts:wmono psegsAUS m mid /\ wmono psegsAUS mid m').
 { split;intros x available. all: destruct (Z_lt_ge_dec (bv_unsigned x) (fb+544)) as [lo|lo];
    destruct (Z_lt_ge_dec (bv_unsigned x) (fb+736)) as [hi|hi].
   all: unfold wview in *;unfold mid in *;
     first [rewrite (local_inside fb m m' x ltac:(lia)) in *|rewrite (local_outside fb m m' x ltac:(lia)) in *];
     first [exact available|apply (wm x);exact available]. }
 destruct wm_parts as [wm1 wm2].
 assert (mid_cells:rw_cells psegsAUS mid (fb+544) cl').
 { eapply (DrvAgree.rw_cells_magree psegsAUS (fun x=>fb+544<=x<fb+736));[|exact cells|rewrite size;lia].
   intros x bound inside. assert (eqn:mid (wa x)=m' (wa x)) by (apply local_inside;rewrite wa_unsigned by exact bound;exact inside).
   split;[exact eqn|]. unfold wview. rewrite eqn;auto. }
 exact (conj local_mu (conj stack_mu (conj wm1 (conj wm2 (conj mid_inv mid_cells))))).
Qed.

Section Store.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024))
 (len:length sv=13%nat).
Lemma local_call R d s m m' c cl cl' tag :
 cells_size cl=192%nat -> cells_size cl'=192%nat -> Back.frame F fb R d s m c sv cl tag ->
 munch [(ac_s1 F-2224,ac_s1 F);(fb+544,fb+736)] m m' ->
 wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rw_cells psegsAUS m' (fb+544) cl' ->
 Back.frame F fb R d s m' c sv cl' tag /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m'.
Proof.
 intros old_size size slot mu wm mi cells. set (mid:=local_memory fb m m').
 pose proof slot as (fp & inv & _). pose proof inv as (la & lbl & err & opened).
 assert (oldmi:mem_inv psegsAUS m).
 { clear -opened. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in *. repeat match type of opened with _ /\ _ => destruct opened as [? opened] end;assumption. }
 destruct (split_writes F fb m m' cl' size oldmi mu wm mi cells) as (local_mu & stack_mu & wm1 & wm2 & mid_inv & mid_cells).
 destruct (LocalState.update_cells F fb ctx block R d s m mid c sv cl cl' tag top len old_size size slot local_mu wm1 mid_inv mid_cells) as [slot_mid keep1].
 pose proof slot_mid as (_ & (la1 & lbl1 & er1 & cell & rel & wf & _) & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_top.
 pose proof ctx as (_ & _ & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 assert (cell':VAT psegsAUS m' (V_A F) c).
 { eapply rw_cells_transport;[exact cell|exact stack_mu|exact wm2|].
   cbn [disjoint_from]. rewrite vcells_size. unfold VSIZE,SAU_V_SIZE in *;intuition lia. }
 assert (stack_writes:munch (Cursor.operand_writes F 2224) mid m').
 { eapply munch_weaken;[|exact stack_mu];intros x away;cbn [Cursor.operand_writes outside] in *;tauto. }
 destruct (Operand.finish F fb sv cl' ctx top block len ltac:(rewrite size;reflexivity)
   R d d s mid m' c c tag 2224 slot_mid ltac:(lia) cell' rel wf eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
   eq_refl eq_refl eq_refl eq_refl eq_refl stack_writes wm2 mi) as [slot' keep2].
 split;[exact slot'|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact keep1|].
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact keep2]. intros x inside;now right.
Qed.
End Store.
