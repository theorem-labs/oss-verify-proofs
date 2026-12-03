(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryWalkA.
Import ListNotations.
Local Open Scope Z_scope.
Module W:=QueryWalkA.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.

Section Complete.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (m:mem) (sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
Definition final (val:Z*DS) s' R' ms := A.fpk (ac_L F) R R' /\ arm_postSAU DriverAstrRepAU.rep HP AI F FB 21 d m sv (wz (ac_gp F)) (wz RATP_A) val s' R' ms.
Lemma done k code dx sx Rx mx lo mid (link y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 s6 s7 s8 s9 s10 y28 y29 y30 y31:word)
   (fr:bvmap 5 word) (fc:bv 32) :
  0<=code<=2 -> 0<=k<=64 -> A.fpk (ac_L F) R Rx -> frm0 fc -> MemInvA DriverAstrRepAU.rep HP AI G Rx dx sx mx ->
  dframeA F FB lo mid sv mx -> dfkA FB mx -> presFA AI G (winArmSAU F FB) m mx -> mfSA k d dx ->
  final (code,dx) sx Rx (W.state F FB mx y5 y6 y7 y13 y14 y15 y16 y17 s6 s7 s8 s9 s10 y28 y29 y30 y31 fr fc
     (wz code) link y10 y11 y12 (wz SAU_DEPI)).
Proof.
 intros range small grow f0 inv df fk keep mf. split;[exact grow|]. unfold arm_postSAU.
 do 22 eexists. eexists fr,fc,mx,lo,mid. split;[reflexivity|]. repeat first [assumption|split;[assumption|]].
 destruct mf. constructor;try assumption;unfold ARM_OUT_MAX,ARM_NOTES_MAX,ARM_TICKS_MAX;lia.
Qed.
End Complete.
