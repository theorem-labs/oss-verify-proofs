(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM SysState ZHooksS GzipReadFileLoopModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSmallCopyCasesA GzipReadAtFileLoopA
  GzipReadFileHandleA GzipReadFileLoopLiftA GzipReadFileLoopRunA.
Local Open Scope Z_scope.
Module File := GzipReadAtFileLoopA.
Module Run := GzipReadFileLoopRunA.
Module Cases := GzipReadSmallCopyCasesA.
Module Model := GzipReadFileLoopModel.
Local Notation count xs := (Z.of_nat (length xs)).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Theorem from_buffered {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     f ff m d g prior ms :
  let len:=n-count prior in
  33040<=D -> n<=32768 -> len+2*n<=Z.of_nat f -> (0<ff)%nat ->
  GzipReadFileHandleA.room g (len+131072) ->
  (forall out,File.copy_buffered resv D n ff (f-Z.to_nat len)%nat g out) ->
  Run.header resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (GzipReadFileLoopLiftA.program f ff n prior g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros len deep width enough ff0 margin services header.
  pose proof header as (offset & mode & how & empty & eof & skip & room & initial).
  destruct ff as [|ff];[lia|].
  destruct initial as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & pre & _ & hand & _).
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (_ & _ & _ & _ & copy).
  destruct (proj1 pre) as (_ & _ & _ & _ & _ & sys & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ (proj1 (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys))) as wf.
  pose proof (proj1 (proj1 hand)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
       _ & _ & _ & _ & _ & _ & ranges & _).
  assert (pos:0<=gz_pos g).
  { assert (bounded:gz_posbound g) by (unfold gz_ranges in ranges;tauto).
    unfold gz_posbound in bounded;rewrite empty in bounded;lia. }
  set (budget:=Z.to_nat len). set (extra:=(f-budget)%nat).
  assert (measure:Z.of_nat budget=len) by (unfold budget,len;lia).
  assert (fits:(budget<=f)%nat /\ 2*n<=Z.of_nat extra) by (unfold extra,len in *;lia).
  destruct (Model.scan_exists budget len prior g (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
    ltac:(unfold len;lia) (copy how) wf) as [out scanned].
  assert (leaf:Run.buffered resv D n (S ff) extra out).
  { pose proof (services out) as promised.
    destruct out as [| |cut remaining acc h sy er];[exact I|exact I|].
    apply promised;[eapply File.buffered_error;exact scanned|].
    apply (File.buffered_room budget len prior g (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
      cut remaining acc h sy er);
      [unfold len;lia|exact skip|exact empty|exact pos|exact wf|exact margin|exact scanned]. }
  replace f with (budget+extra)%nat at 1 by (unfold extra;lia).
  eapply (Run.run resv D n (S ff) extra out L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    deep width leaf budget m d g prior ms);[fold len;lia|exact header|exact scanned].
Qed.

Theorem run {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     f ff m d g prior ms :
  let len:=n-count prior in
  33040<=D -> n<=32768 -> len+2*n<=Z.of_nat f -> (0<ff)%nat ->
  GzReadM.gz_serious g=false -> GzipReadFileHandleA.room g (len+131072) -> Cases.services resv D n ->
  Run.header resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (GzipReadFileLoopLiftA.program f ff n prior g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros len deep width fuel fetch normal margin services header.
  eapply from_buffered;first [exact deep|exact width|exact fuel|exact fetch|exact margin|exact header|idtac].
  intros out. destruct ff as [|ff];[lia|]. apply Cases.buffered;try assumption.
  assert (0<len) by (unfold len;pose proof (proj1 header);lia).
  rewrite Nat2Z.inj_sub by (unfold len in *;lia). rewrite Z2Nat.id by lia;lia.
Qed.
