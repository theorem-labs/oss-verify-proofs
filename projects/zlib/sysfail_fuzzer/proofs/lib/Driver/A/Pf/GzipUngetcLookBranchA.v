(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk RunConst Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcFrameA GzUngetcCellsA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcNegativeA GzUngetcWalkA GzUngetcWalkChkA GzUngetcWalkSeekA GzipUngetcReadyWalkA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcLookStatus.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcRetryReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcClearDispatchA GzUngetcWalkSeekA.
Section Exit.
Context {rc:runConstT}.
Lemma child Q R top lo p ch h m low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  (gz_again h<>0 \/ gz_skip h<>0) -> 0<=gz_skip h<2^63 -> 0<gz_size h -> 0<p -> 0<=top<2^64 -> p+248<=top-192 ->
  mem_inv psegsAS m -> stk psegsAS m lo (top + -192) -> nrl_geoA 192 top lo -> nrl_fpA R 192 top ->
  shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAS m (p+112) [C8(wz(gz_skip h))] -> rw_cells psegsAS m (p+120) [C4(wz(gz_err h))] ->
  rw_cells psegsAS m (p+76) [C4(wz(gz_again h))] -> rw_cells psegsAS m (p+40) [C4(wz(gz_size h))] ->
  -2^31<=gz_err h<2^31 -> 0<=gz_again h<=1 -> 0<=gz_size h<2^31 ->
  rw_cells psegsAS m (top + -192) (GzUngetcWalkA.gzua_frame0 low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) ->
  (gz_again h<>0 -> forall final lower,
    munch [(top + -192,top)] m final -> wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo (top + -192) ->
    rw_cells psegsAS final (top + -192) (GzUngetcWalkA.gzua_frame0 lower ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) ->
    rw_cells psegsAS final (top + -112) [C8(wz(p+120))] -> rw_cells psegsAS final (top + -128) [C8(wz(shadow_of p+15))] ->
    evtF psegsAS R Q (MS (mkR (wz GZUA_SEEKT) (wz(top + -192)) gp tp t0 t1 t2 (wz ch) (wz p) (wz p) (wz 0) (wz 0) a3 (wz(p+120)) a5 a6 a7
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_error) fc None final (seg_rom psegsAS))) ->
  (gz_again h=0 -> 0<gz_skip h -> forall final lower b2,
    munch [(top + -192,top)] m final -> wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo (top + -192) ->
    rw_cells psegsAS final (top + -192) (GzUngetcWalkA.gzua_frame0 lower ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) ->
    rw_cells psegsAS final (top + -112) [C8(wz(p+120))] -> rw_cells psegsAS final (top + -128) [C8(wz(shadow_of p+15))] ->
    evtF psegsAS R Q (MS (mkR link (wz(top + -192)) gp tp t0 t1 t2 (wz ch) (wz p) (wz(gz_skip h)) (wz 0) b2 a3 (wz(p+120)) a5 a6 a7
      (wz SHB) s3 (wz(p+112)) s5 s6 s7 s8 (wz(Z.shiftr p 3+SHB+14)) s10 s11 t3 t4 t5 t6) fr (wz GZUA_SKIP_SETUP) fc None final (seg_rom psegsAS))) ->
  evtF psegsAS R Q (MS (mkR link (wz(top + -192)) gp tp t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz GZUA_RET_LOOK) fc None m (seg_rom psegsAS)).
Proof.
  intros pending skipped allocated ptr width apart valid below geo foot shadow block area skip err again size er ar sz saved retry seek.
  assert (kept:forall mx,munch [(top + -192,top)] m mx -> wmono psegsAS m mx -> gz_blkA mx p /\
    rw_cells psegsAS mx (p+76) [C4(wz(gz_again h))] /\ rw_cells psegsAS mx (p+112) [C8(wz(gz_skip h))]).
  { intros mx writes wm. split.
    - eapply gz_blkA_munch;[lia| |exact block|exact writes]. intros a hit.
      pose proof geo as (_ & _ & _ & floor & _). change (~(top + -192<=a<top) /\ True);split;[lia|exact I].
    - split;eapply rw_cells_transport;[exact again|exact writes|exact wm| |exact skip|exact writes|exact wm|];
        cbn [disjoint_from cells_size csize Nat.add];intuition lia. }
  eapply GzUngetcWalkChkA.gzua_chk with (er:=gz_err h)(w76:=gz_again h)(sz:=gz_size h)(lo:=lo);
    [exact width|exact ptr|exact er|lia|exact sz|exact valid|exact below|exact saved|exact geo|exact foot|
     left;exact apart|exact shadow|exact block|exact area|exact err|exact again|exact size| |].
  - intros;lia.
  - intros _ mx l64 l16 b1 b2 edits writes mi st cells.
    destruct (kept mx edits writes) as (blk & ag & _).
    destruct (Z.eq_dec (gz_again h) 0) as [clear|active].
    + rewrite clear in ag. eapply GzipUngetcReadyWalkA.clear_both with (lo:=lo);[exact width|exact ptr|exact mi|exact st|exact cells|exact geo|exact foot|left;exact apart|exact blk|exact area|exact ag|].
      intros final lower changed wm mi2 st2 cells2 error shadow2. pose proof (munch_trans _ _ _ _ edits changed) as total. pose proof (wmono_trans _ _ _ _ writes wm) as mono.
      destruct (kept final total mono) as (block2 & _ & skip2).
      eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=gz_skip h);[exact ptr|lia|exact mi2|exact (proj1 foot)|exact block2|exact area|exact skip2|intros;tauto|].
      intros positive. eapply seek;try eassumption;lia.
    + assert (one:gz_again h=1) by lia. rewrite one in ag.
      eapply GzipUngetcClearDispatchA.retry with (lo:=lo);[exact width|exact ptr|exact mi|exact st|exact cells|exact geo|exact foot|left;exact apart|exact blk|exact area|exact ag|].
      intros final lower changed wm mi2 st2 cells2 error shadow2. apply retry with (lower:=lower);try assumption;
        first [eapply munch_trans;eassumption|eapply wmono_trans;eassumption].
Qed.
End Exit.
