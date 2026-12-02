(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzReadFuel GzErrorS StrError SysState ZHooksS
  GzipBufferedGets GzipGetsFileModel GzipReadSmallCopyModel GzipReadFileReloadModel GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchCopyModelP gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdXRepU GzLoadXhPfU.
Import ListNotations. Local Open Scope Z_scope.
Module B := GzipBufferedGets.
Module File := GzipReadSmallCopyModel.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation ghost := ZHooksS.mkGS.
Local Notation hooks := (ZHooksS.hooksS ZHooksD.G0).
Local Notation loop f := (GzGetsM.gzgets_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m (S f)) hooks).

Inductive result :=
| Done (line:list Z) (handle:gzst) (sys:SysState.sysS) (errno:Z)
| Other
| Exhausted.

Definition stopped left g :=
  ((left<=?gz_have g) || match GzGetsM.eol_index (B.chunk g left) 0 with Some _=>true | None=>false end)%bool.

 
Definition supplies r err (bytes:list Z) :=
  if r <? 0 then ((err =? SysState.EAGAIN) && negb (length bytes =? 0)%nat)%bool else true.

Lemma supplies_spec r err bytes : supplies r err bytes=true <-> File.ordinary r err bytes.
Proof.
  unfold supplies,File.ordinary. destruct (Z.ltb_spec r 0);[|intuition lia].
  rewrite Bool.andb_true_iff,Z.eqb_eq,Bool.negb_true_iff,Nat.eqb_neq.
  destruct bytes;simpl length;intuition (congruence || lia).
Qed.

Fixpoint collect fuel left acc g sy :=
  match fuel with
  | O=>Exhausted
  | S rest=>
    match gz_out g with
    | None=>Other
    | Some (bo,oo)=>
      let '(r,bytes,next,errno):=GzipReadFileReloadModel.load g (2*gz_size g) sy in
      if negb (supplies r errno bytes) then Other else
      let h:=File.fetched g bo oo r bytes in
      if gz_have h=?0 then Done acc (gz_set_past 1 h) next errno else
      if stopped left h then
        let line:=B.line (B.chunk h left) in Done (acc++line) (GzGetsM.gz_x_consume (count line) h) next errno
      else collect rest (left-gz_have h) (acc++B.chunk h left) (GzGetsM.gz_x_consume (gz_have h) h) next
    end
  end.

Local Lemma filled_count g bo oo r bytes : gz_have (File.fetched g bo oo r bytes)=count bytes.
Proof. reflexivity. Qed.

Theorem enough fuel left acc g sy :
  0<left<=Z.of_nat fuel -> collect fuel left acc g sy<>Exhausted.
Proof.
  revert left acc g sy. induction fuel as [|fuel IH];intros left acc g sy budget;[lia|].
  cbn [collect]. destruct (gz_out g) as [[bo oo]|];[|discriminate].
  destruct (GzipReadFileReloadModel.load g (2*gz_size g) sy) as [[[r bytes] next] errno].
  destruct (supplies r errno bytes);[|discriminate]. set (h:=File.fetched g bo oo r bytes).
  destruct (Z.eqb_spec (gz_have h) 0) as [empty|some];[discriminate|].
  unfold stopped. destruct (Z.leb_spec left (gz_have h));[discriminate|].
  destruct (GzGetsM.eol_index (B.chunk h left) 0);[discriminate|].
  apply IH. unfold h in *;rewrite filled_count in *;lia.
Qed.

Definition ready g := gz_have g=0 /\ gz_how g=COPY /\ gz_again g=0 /\ gz_skip g=0 /\ (gz_err g=0 \/ gz_err g= -5).

Definition refill_ready g := gz_have g=0 /\ gz_how g=COPY /\ gz_skip g=0 /\ (gz_err g=0 \/ gz_err g= -5).

Lemma ready_for_refill g : ready g -> refill_ready g.
Proof. unfold ready,refill_ready;tauto. Qed.

Lemma drained_ready g bo oo r bytes :
  let h:=File.fetched g bo oo r bytes in refill_ready g ->
  refill_ready (GzGetsM.gz_x_consume (gz_have h) h).
Proof.
  intros h (_ & how & skip & normal). unfold refill_ready,h,File.fetched.
  destruct (r<?0),(r=?0);change (count bytes-count bytes=0 /\ gz_how g=COPY /\ gz_skip g=0 /\ (gz_err g=0 \/ gz_err g= -5));
    repeat first [assumption|split|apply Z.sub_diag].
Qed.

Local Lemma read_handle g bo oo r bytes sy next err :
  GzReadM.gz_rhinv g -> gz_have g=0 -> gz_out g=Some (bo,oo) -> SysState.sys_wf sy ->
  GzipReadFileReloadModel.load g (2*gz_size g) sy=(r,bytes,next,err) ->
  GzReadM.gz_rhinv (File.fetched g bo oo r bytes) /\ SysState.sys_wf next.
Proof.
  intros rh empty out wf trace.
  assert (size:0<gz_size g).
  { destruct rh as (_ & _ & [(_ & _ & missing)|(positive & _)] & _);[congruence|assumption]. }
  pose proof (File.fill_length g sy r bytes next err size wf trace) as used.
  split;[|exact (GzipReadFileReloadModel.load_wf g (2*gz_size g) sy r bytes next err ltac:(lia) wf trace)].
  assert (capacity:count bytes<=2*gz_size g) by (destruct (0<?r);lia).
  unfold File.fetched,File.stored. destruct (r<?0).
  { apply GzFetchCopyModelP.cm_rhinv_copy_out;[|exact out|reflexivity|exact capacity].
    exact (GzLoadXhPfU.rhinv_xend_xfer g 1 rh empty). }
  destruct (r=?0).
  - apply GzFetchCopyModelP.cm_rhinv_copy_out;[|exact out|reflexivity|exact capacity].
    exact (GzLoadXhPfU.rhinv_xend_xfer g 2 rh empty).
  - apply GzFetchCopyModelP.cm_rhinv_copy_out;[|exact out|reflexivity|exact capacity].
    exact (GzLoadXhPfU.rhinv_xend_xfer g 0 rh empty).
Qed.

Local Lemma newline bytes pos k : GzGetsM.eol_index bytes pos=Some k -> In 10 bytes.
Proof.
  revert pos. induction bytes as [|b rest IH];intros pos found;cbn [GzGetsM.eol_index] in found;[discriminate|].
  destruct (Z.eqb_spec b 10);[now left|right;eapply IH;exact found].
Qed.

Theorem sound f fuel left acc g sy line final next errno t sc cfg e log :
  refill_ready g -> GzReadM.gz_rhinv g -> SysState.sys_wf sy -> 0<left ->
  collect fuel left acc g sy=Done line final next errno ->
  loop f fuel (S f) left acc g (ghost t sc cfg sy e log)=Prog.MRet ((line,final),ghost t sc cfg next errno log).
Proof.
  revert left acc g sy e. induction fuel as [|fuel IH];intros left acc g sy e active rh wf width result;
    cbn [collect] in result;[discriminate|].
  destruct (gz_out g) as [[bo oo]|] eqn:out;[|discriminate].
  destruct (GzipReadFileReloadModel.load g (2*gz_size g) sy) as [[[r bytes] sy'] err] eqn:trace.
  destruct (supplies r err bytes) eqn:supplied;[|discriminate]. apply supplies_spec in supplied.
  pose proof active as (empty & how & skip & normal).
  destruct (read_handle g bo oo r bytes sy sy' err rh empty out wf trace) as (valid & wf').
  assert (gate:(GzReadM.gz_serious g && (gz_again g=?0))%bool=false).
  { unfold GzReadM.gz_serious,ZIface.Z_OK,ZIface.Z_BUF_ERROR;destruct normal as [->| ->];reflexivity. }
  rewrite (GzipGetsFileModel.ordinary f fuel left acc g bo oo t sc cfg sy e log r bytes sy' err empty how out gate supplied trace).
  set (h:=File.fetched g bo oo r bytes) in *.
  destruct (Z.eqb_spec (gz_have h) 0) as [ended|some];[injection result as <- <- <- <-;reflexivity|].
  assert (have:0<gz_have h) by (pose proof valid as (_ & _ & _ & bound & _);lia).
  unfold stopped in result. destruct (Z.leb_spec left (gz_have h)) as [fits|short].
  - injection result as <- <- <- <-. apply B.buffered_loop;auto.
  - destruct (GzGetsM.eol_index (B.chunk h left) 0) as [k|] eqn:find.
    + injection result as <- <- <- <-. apply B.buffered_loop;try assumption. right;eapply newline;exact find.
    + rewrite B.buffered_continue by first [assumption|lia]. apply IH;try assumption;try lia.
      * exact (drained_ready g bo oo r bytes active).
      * rewrite gzgets_siteP_runW.gzs43_consume_xfer. apply GzGrowS_proof.rhinv_xfer;
          first [exact valid|lia|intros bad;lia|change (0<=gz_skip h);pose proof valid as (_ & _ & _ & _ & _ & _ & _ & sk & _);lia].
Qed.

Definition terminated_line (line:list Z) := match line with []=>None | _=>Some (line++[0]) end.

Theorem public f skipfuel n g sy line final next errno t sc cfg e log :
  1<n -> ready g -> GzReadM.gz_rhinv g -> SysState.sys_wf sy ->
  collect (Z.to_nat (n-1)) (n-1) [] g sy=Done line final next errno ->
  GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m (S f)) hooks skipfuel (S f) n g (ghost t sc cfg sy e log)=
    Prog.MRet ((terminated_line line,final),ghost t sc cfg next errno log).
Proof.
  intros width active valid wf result. pose proof active as (_ & _ & again & skip & normal).
  rewrite B.enter by first [assumption|lia|exact (proj1 valid)|right;exact normal].
  rewrite (proj2 (Z.eqb_neq (n-1) 0) ltac:(lia)). unfold ZIface.sbind at 1.
  rewrite (sound f (Z.to_nat (n-1)) (n-1) [] g sy line final next errno t sc cfg e log (ready_for_refill g active) valid wf ltac:(lia) result).
  destruct line;[cbn [Prog.mbind fst snd length Nat.eqb andb];rewrite (proj2 (Z.ltb_lt 1 n) width)|];reflexivity.
Qed.

Theorem after_buffer f skipfuel n g sy line final next errno t sc cfg e log :
  let left:=n-1 in let prefix:=B.chunk g left in let drained:=GzGetsM.gz_x_consume (gz_have g) g in
  0<gz_have g<left -> GzGetsM.eol_index prefix 0=None -> GzReadM.gz_rhinv g -> ready drained -> SysState.sys_wf sy ->
  collect (Nat.pred (Z.to_nat left)) (left-gz_have g) prefix drained sy=Done line final next errno ->
  GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m (S f)) hooks skipfuel (S f) n g (ghost t sc cfg sy e log)=
    Prog.MRet ((terminated_line line,final),ghost t sc cfg next errno log).
Proof.
  intros left prefix drained short miss rh active wf result.
  pose proof active as (_ & _ & again & skip & normal).
  change (gz_again g=0) in again. change (gz_skip g=0) in skip.
  rewrite B.enter by first [assumption|exact (proj1 rh)|unfold left in *;lia|left;lia].
  fold left. rewrite (proj2 (Z.eqb_neq left 0) ltac:(lia)).
  destruct (Z.to_nat left) as [|fuel] eqn:turns;[lia|].
  unfold ZIface.sbind at 1. rewrite B.buffered_continue by first [exact rh|exact short|exact miss].
  cbn [app]. fold drained prefix.
  assert (valid:GzReadM.gz_rhinv drained).
  { unfold drained. rewrite gzgets_siteP_runW.gzs43_consume_xfer. apply GzGrowS_proof.rhinv_xfer;
      first [exact rh|lia|intros bad;lia]. }
  rewrite (sound f fuel (left-gz_have g) prefix drained sy line final next errno t sc cfg e log (ready_for_refill drained active) valid wf ltac:(lia) result).
  destruct line;[cbn [Prog.mbind fst snd length Nat.eqb andb];rewrite (proj2 (Z.ltb_lt 1 n) ltac:(unfold left in *;lia))|];reflexivity.
Qed.
