(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA ASpPresSAU A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
Import ListNotations.
Local Open Scope Z_scope.
Section Query.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=sp+SAU_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) (len:length sv=13%nat)
  (fp:fpA F R) (inv:MemInvAc DriverAstrRepAU.rep HP AI G R d s m c) (frame:dframeA F FB lo mid sv m) (fk:dfkA FB m) (pc:d_pc d<=d_fe d).

Lemma restore depth m1 : 0<=depth<=32768 -> munch [(sp-depth,sp)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
  MemInvAc DriverAstrRepAU.rep HP AI G R d s m1 c /\ dframeA F FB lo mid sv m1 /\ dfkA FB m1 /\ presFA AI G (winArmSAU F FB) m m1.
Proof.
  intros depth_ok moved wm mi1. destruct inv as (la & lb & er & mo).
  pose proof mo as (vat & (_ & _ & vpc & _) & _ & _ & _ & heap & _).
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof ctx as (align & lo0 & depth0 & height & high & _ & _ & htop & _).
  assert (vt:V_A F+SAU_V_SIZE<=ATOP) by (change (V_A G+SAU_V_SIZE<=ATOP);eapply A_sitesA.zV_top;[exact site|exact heap]).
  unfold ARM_STACK_A,SAU_DS_FRAME in *.
  assert (vat1:VAT psegsAUS m1 (V_A F) c).
  { unfold VAT in vat |- *. eapply ASpPresSAU.rw_cells_munchD;[exact vat|exact moved|]. rewrite vcells_size.
    cbn [disjoint_from]. change VSIZE with SAU_V_SIZE. split;[left;lia|constructor]. }
  assert (same:set_pc c (d_pc d)=c) by (rewrite <-vpc;destruct c;reflexivity).
  assert (sid:sd_pc d (d_pc d)=d) by (destruct d;reflexivity).
  assert (vt1:VAT psegsAUS m1 (V_A F) (set_pc c (d_pc d))) by now rewrite same.
  assert (wide:munch (LocalCursorA.writes F depth) m m1) by (intros x h;apply moved;cbn [LocalCursorA.writes outside] in *;tauto).
  pose proof (LocalCursorA.advance DriverAstrRepAU.rep HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
    ltac:(DriverAstrCallsAU.operation_frame) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
    F FB R d s m m1 c sv lo mid (d_pc d) depth ctx top fake len (ex_intro _ la (ex_intro _ lb (ex_intro _ er mo))) frame fk depth_ok ltac:(lia) vt1 wide wm mi1) as a.
  now rewrite same,sid in a.
Qed.
End Query.
