(*         (E9p,           ): J6S/InffastFastOk over InflateInvC.pinvc (FASTOKc, in the words of       's
   J6U/InflA_LenF.fastok_stmt). DEBT in LEN mode now comes from bcnt, not from binv. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvDec InfcKit
  InflateInvFastA InflateInvFastB InfcFast InfcArms1 InfcArms3 InfcArms4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* [comment removed for export] *)
Lemma lcons_nonneg : forall s h, 0 <= lcons s h.
Proof.
  intros s h. unfold lcons. cbv zeta. destruct (is_linkop _);
    [match goal with |- 0 <= code_bits ?a + code_bits ?b => pose proof (code_bits_bound a); pose proof (code_bits_bound b) end
    |match goal with |- 0 <= code_bits ?a => pose proof (code_bits_bound a) end]; lia.
Qed.

Lemma DEBT_LEN : forall NI NO WN TOT0 s c r, pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> DEBT (mkW s c r).
Proof.
  intros NI NO WN TOT0 s c r PI Hm.
  pose (w := mkW s c r). change (mkW s c r) with w in PI |- *. change s with (w_s w) in Hm. clearbody w. clear s c r.
  (* pinvc: DEBT from bcnt (bits <= 8 * next + 7) and a code's length being nonnegative *)
  destruct w as [s c r]. destruct PI as (_ & _ & _ & _ & BI & _). unfold bcnt in BI. cbn [w_r] in BI.
  unfold DEBT. cbn [w_s w_r]. intros h' Hh' M. pose proof (lcons_nonneg s h'). lia.
Qed.

(* [comment removed for export] *)
Theorem fastok : forall (NI NO WN TOT0 : Z) s c r,
  pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
  gFAST (mkW s c r) = true /\ pinvc NI NO WN TOT0 (LOAD (inflate_fast (RESTORE (mkW s c r))))
  /\ ir_bits (w_r (LOAD (inflate_fast (RESTORE (mkW s c r))))) < 8.
Proof.
  (* zlib 1.4 (            ,           ): the LEN fast path also needs bits < 8 (inflate.c 1.4 l.924), as
     J6S/InffastFastOk and s1's J6U/InflA_LenF.fastok_stmt *)
  intros NI NO WN TOT0 s c r PI Hm H6 H258 H8.
  pose proof PI as ([NI32 NO32] & _).
  assert (FC : fastcond ivar_ref (w_r (mkW s c r)) = true).
  { unfold fastcond. cbn [w_r iv_fast ivar_ref].
    rewrite (proj2 (Z.leb_le _ _) H6), (proj2 (Z.leb_le _ _) H258), (proj2 (Z.ltb_lt _ _) H8). reflexivity. }
  destruct (fast_ok ivar_ref NI NO WN TOT0 NO32 (mkW s c r) PI Hm FC (DEBT_LEN NI NO WN TOT0 s c r PI Hm)) as (G & P & B & _).
  split; [exact G|]. split; [exact P | exact B].
Qed.
