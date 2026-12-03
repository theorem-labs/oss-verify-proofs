(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzRdSFuel ZHooksS GzBoundS GzRdOpsMF SysState
  GzipBufferedGets GzipReadAtSkipBufferModel.
Import ListNotations. Local Open Scope Z_scope.
Module Buffer := GzipReadAtSkipBufferModel.

Lemma skipped_budget s g : gz_ranges g -> 0<gz_skip g<=gz_have g ->
  GzBoundS.gz_runU s g -> GzBoundS.gz_runU s (Buffer.skipped g).
Proof.
  intros ranges covered budget. assert (bounds:gz_s64 (gz_pos g) /\ gz_posbound g) by (unfold gz_ranges in ranges;tauto).
  assert (pos:SysState.s64 (gz_pos g+gz_skip g)=gz_pos g+gz_skip g).
  { apply GzRdOpsMF.s64_id;unfold gz_s64,gz_posbound,GZ_OFF_MAX in bounds;lia. }
  unfold GzBoundS.gz_runU,GzBoundS.gz_lowU,GzBoundS.gz_sum in *.
  change ((0<=0 /\ 0<=SysState.s64 (gz_pos g+gz_skip g)+(gz_have g-gz_skip g)) /\
    SysState.s64 (gz_pos g+gz_skip g)+0+(gz_have g-gz_skip g)<=GzBoundS.GZ_STEP*(s+1)).
  rewrite pos;lia.
Qed.

Section Gets.
Variable message : Z -> list Z.
Variable clear : forall {G}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
Variable look : forall {G}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
Variable decompress : forall {G}, ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
Context {G} (hooks:ZHooksS.gzhooks G).
Local Notation gets := (GzGetsM.gzgets_m message (@clear) (@look) (@decompress) hooks).
Local Notation loop := (GzGetsM.gzgets_loop message (@clear) (@look) (@decompress) hooks).
Local Notation skip := (GzReadM.gz_skip_m message (@clear) (@look) (@decompress) hooks).

Lemma skip_buffer sf fetch g : 0<gz_skip g<=gz_have g ->
  skip (S sf) fetch g=ZIface.sret (0,Buffer.skipped g).
Proof.
  intro covered. cbn [GzReadM.gz_skip_m GzReadM.gz_skip_loop].
  rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),Buffer.skip_have by lia. reflexivity.
Qed.

Theorem continue sf fetch n g :
  gz_mode g=GZ_READ -> gz_again g=0 -> 1<=n -> 0<gz_skip g<=gz_have g ->
  let h:=Buffer.skipped g in let left:=n-1 in
  gets (S sf) fetch n g = ZIface.sbind
    (if left=?0 then ZIface.sret ([],h) else loop (Z.to_nat left) fetch left [] h)
    (fun '(bytes,g')=>if (length bytes=?0)%nat && (1<?n) then ZIface.sret (None,g')
                      else ZIface.sret (Some (bytes++[0]),g')).
Proof.
  intros read again width covered h left. unfold GzGetsM.gzgets_m.
  rewrite (proj2 (Z.ltb_ge n 1) width),read,again,!Z.eqb_refl.
  rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),Bool.andb_false_r.
  unfold ZIface.sbind,ZIface.sret;cbn [negb Prog.mbind fst snd].
  rewrite (proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)),skip_buffer by exact covered. reflexivity.
Qed.

Theorem one fetch g :
  gz_mode g=GZ_READ -> gz_again g=0 -> 0<gz_skip g<=gz_have g ->
  gets (GzRdSFuel.GZ_RD_SFUEL g) fetch 1 g=ZIface.sret (Some [0],Buffer.skipped g).
Proof.
  intros read again covered. destruct (GzRdSFuel.GZ_RD_SFUEL g) as [|sf] eqn:fuel.
  - unfold GzRdSFuel.GZ_RD_SFUEL in fuel. assert (0<Z.to_nat (gz_skip g))%nat by lia. lia.
  - rewrite continue by (assumption || lia). reflexivity.
Qed.

Theorem unsought sf after fetch n g :
  gz_mode g=GZ_READ -> gz_again g=0 -> 1<=n -> 0<gz_skip g<=gz_have g ->
  (gz_skip g<gz_have g \/ gz_err g=ZIface.Z_OK \/ gz_err g=ZIface.Z_BUF_ERROR) ->
  gets (S sf) fetch n g=gets after fetch n (Buffer.skipped g).
Proof.
  intros read again width covered accepted. rewrite continue by assumption.
  symmetry. apply GzipBufferedGets.enter;[exact read|exact again|reflexivity|exact width|].
  change (gz_have g-gz_skip g<>0 \/ gz_err g=ZIface.Z_OK \/ gz_err g=ZIface.Z_BUF_ERROR). intuition lia.
Qed.

Theorem public fetch n g :
  gz_mode g=GZ_READ -> gz_again g=0 -> 1<=n -> 0<gz_skip g<=gz_have g ->
  (gz_skip g<gz_have g \/ gz_err g=ZIface.Z_OK \/ gz_err g=ZIface.Z_BUF_ERROR) ->
  gets (GzRdSFuel.GZ_RD_SFUEL g) fetch n g=gets (GzRdSFuel.GZ_RD_SFUEL (Buffer.skipped g)) fetch n (Buffer.skipped g).
Proof.
  intros read again width covered accepted. destruct (GzRdSFuel.GZ_RD_SFUEL g) as [|sf] eqn:fuel.
  - unfold GzRdSFuel.GZ_RD_SFUEL in fuel. assert (0<Z.to_nat (gz_skip g))%nat by lia. lia.
  - apply unsought;assumption.
Qed.
End Gets.
