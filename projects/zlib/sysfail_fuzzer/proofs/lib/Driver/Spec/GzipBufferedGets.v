(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzipBufferedRead ZHooksS.
Import ListNotations.
Local Open Scope Z_scope.

Definition accepted g := gz_mode g=GZ_READ /\ gz_again g=0 /\ gz_skip g=0 /\
  (gz_err g=0 \/ gz_err g=(-5) \/ 0<gz_have g).

Fixpoint line (bytes : list Z) : list Z :=
  match bytes with
  | [] => []
  | b :: rest => b :: (if b =? 10 then [] else line rest)
  end.

Definition chunk g left :=
  firstn (Z.to_nat (Z.min (gz_have g) left)) (GzGetsM.gz_x_avail g).

Lemma chunk_length g left : GzReadM.gz_rhinv g -> 0 < gz_have g -> 0 <= left ->
  Z.of_nat (length (chunk g left)) = Z.min (gz_have g) left.
Proof.
  intros valid have capacity.
  pose proof (GzipBufferedRead.bytes_length g (gz_have g) valid ltac:(lia)) as available.
  change (Z.of_nat (length (GzGetsM.gz_x_avail g)) = gz_have g) in available.
  unfold chunk. rewrite length_firstn, Nat.min_l by lia. lia.
Qed.

Local Lemma line_prefix bytes : firstn (length (line bytes)) bytes = line bytes.
Proof.
  induction bytes as [|b rest IH]; [reflexivity|].
  cbn [line]. destruct (b =? 10); cbn; [reflexivity|now rewrite IH].
Qed.

Local Lemma scan bytes start :
  match GzGetsM.eol_index bytes start with
  | Some k => k+1 = start + Z.of_nat (length (line bytes))
  | None => line bytes = bytes /\ ~ In 10 bytes
  end.
Proof.
  revert start. induction bytes as [|b rest IH]; intros start; cbn [GzGetsM.eol_index line].
  - split; [reflexivity|easy].
  - destruct (Z.eqb_spec b 10) as [->|different]; [cbn; lia|].
    specialize (IH (start+1)). destruct (GzGetsM.eol_index rest (start+1)) as [k|].
    + cbn [length]. lia.
    + destruct IH as [whole absent]. rewrite whole. split; [reflexivity|cbn; tauto].
Qed.

 
Lemma copy_window g left : GzReadM.gz_rhinv g -> 0<gz_have g -> 0<left ->
  let bytes:=line (chunk g left) in let n:=Z.of_nat (length bytes) in
  0<n<=Z.min (gz_have g) left /\ GzipBufferedRead.bytes g n=bytes /\
  match GzGetsM.eol_index (chunk g left) 0 with Some k=>n=k+1 | None=>n=Z.min (gz_have g) left end.
Proof.
  intros valid have space bytes n. set (input:=chunk g left) in *.
  pose proof (chunk_length g left valid have ltac:(lia)) as size;fold input in size.
  assert (prefix:firstn (length bytes) input=bytes) by apply line_prefix.
  assert (upper:n<=Z.of_nat (length input)).
  { pose proof (f_equal (@length Z) prefix) as same. rewrite length_firstn in same;unfold n;lia. }
  assert (positive:0<n).
  { unfold n,bytes. destruct input as [|b tail];[cbn in size;lia|cbn [line length];lia]. }
  split;[lia|]. split.
  - assert (same:input=GzipBufferedRead.bytes g (Z.min (gz_have g) left)).
    { unfold input,chunk,GzGetsM.gz_x_avail,GzipBufferedRead.bytes.
      destruct (gz_out g) as [[bo out]|];[rewrite firstn_firstn,Nat.min_l by lia;reflexivity|now rewrite firstn_nil]. }
    rewrite <-prefix. rewrite same. unfold GzipBufferedRead.bytes. unfold n. rewrite Nat2Z.id.
    destruct (gz_out g) as [[bo out]|];[rewrite firstn_firstn,Nat.min_l by (unfold n in upper;lia);reflexivity|now rewrite firstn_nil].
  - pose proof (scan input 0) as index. destruct (GzGetsM.eol_index input 0) as [k|];[unfold n,bytes;lia|].
    destruct index as (whole & _). unfold n,bytes;now rewrite whole.
Qed.

Lemma copy_shape g left : GzReadM.gz_rhinv g -> 0<gz_have g -> 0<left ->
  (left<=gz_have g \/ In 10 (chunk g left)) ->
  let bytes:=line (chunk g left) in let n:=Z.of_nat (length bytes) in
  0<n<=Z.min (gz_have g) left /\ GzipBufferedRead.bytes g n=bytes /\
  match GzGetsM.eol_index (chunk g left) 0 with Some k=>n=k+1 | None=>n=left end.
Proof.
  intros valid have space stop bytes n.
  destruct (copy_window g left valid have space) as (size & copied & result).
  split;[exact size|]. split;[exact copied|].
  pose proof (scan (chunk g left) 0) as scanned.
  destruct (GzGetsM.eol_index (chunk g left) 0);[exact result|].
  destruct scanned as (_ & absent). destruct stop as [fits|found];[rewrite Z.min_r in result by lia;exact result|contradiction].
Qed.

Section Gets.
  Variable message : Z -> list Z.
  Variable clear : forall {G}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable look : forall {G}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable decompress : forall {G}, ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
  Context {G} (hooks : ZHooksS.gzhooks G).
  #[local] Abbreviation loop := (GzGetsM.gzgets_loop message (@clear) (@look) (@decompress) hooks).
  #[local] Abbreviation gets := (GzGetsM.gzgets_m message (@clear) (@look) (@decompress) hooks).

  Lemma buffered_round fuel fetch left acc g s :
    0<gz_have g -> 0<left -> GzReadM.gz_rhinv g ->
    let input:=chunk g left in let bytes:=line input in let n:=Z.of_nat (length bytes) in
    let next:=GzGetsM.gz_x_consume n g in
    loop (S fuel) fetch left acc g s =
      match GzGetsM.eol_index input 0 with
      | Some _=>Prog.MRet ((acc++bytes,next),s)
      | None=>if left-n =? 0 then Prog.MRet ((acc++bytes,next),s)
              else loop fuel fetch (left-n) (acc++bytes) next s
      end.
  Proof.
    intros have capacity valid input bytes n next.
    assert (nonzero:(gz_have g=?0)=false) by (apply Z.eqb_neq;lia).
    cbn [GzGetsM.gzgets_loop];rewrite nonzero.
    cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd andb];rewrite nonzero.
    fold (chunk g left);fold input.
    destruct (copy_window g left valid have capacity) as (_ & _ & count).
    fold input bytes n in count.
    assert (prefix:firstn (Z.to_nat n) input=bytes) by (unfold n,bytes;rewrite Nat2Z.id;apply line_prefix).
    destruct (GzGetsM.eol_index input 0) as [i|];cbv zeta;rewrite <-count,prefix.
    - now rewrite Bool.orb_true_r.
    - rewrite Bool.orb_false_r;destruct (left-n=?0);reflexivity.
  Qed.

  Lemma buffered_loop fuel fetch left acc g s :
    0 < gz_have g -> 0 < left -> GzReadM.gz_rhinv g ->
    (left <= gz_have g \/ In 10 (chunk g left)) ->
    let bytes := line (chunk g left) in
    loop (S fuel) fetch left acc g s =
      Prog.MRet ((acc ++ bytes, GzGetsM.gz_x_consume (Z.of_nat (length bytes)) g),s).
  Proof.
    intros have capacity valid stop bytes. rewrite buffered_round by assumption.
    pose proof (copy_shape g left valid have capacity stop) as (_ & _ & count).
    destruct (GzGetsM.eol_index (chunk g left) 0);[reflexivity|].
    fold bytes in count |- *. rewrite count,Z.sub_diag,Z.eqb_refl. reflexivity.
  Qed.

  Lemma buffered_continue fuel fetch left acc g s :
    0<gz_have g<left -> GzReadM.gz_rhinv g -> GzGetsM.eol_index (chunk g left) 0=None ->
    loop (S fuel) fetch left acc g s =
      loop fuel fetch (left-gz_have g) (acc++chunk g left) (GzGetsM.gz_x_consume (gz_have g) g) s.
  Proof.
    intros width valid miss. rewrite buffered_round by first [lia|assumption]. rewrite miss.
    pose proof (scan (chunk g left) 0) as scanned;rewrite miss in scanned.
    destruct scanned as (whole & _). rewrite whole,chunk_length by first [lia|assumption].
    rewrite Z.min_l by lia. rewrite (proj2 (Z.eqb_neq (left-gz_have g) 0) ltac:(lia)). reflexivity.
  Qed.

  Lemma enter skipfuel fetch len g :
    gz_mode g = GZ_READ -> gz_again g = 0 -> gz_skip g = 0 -> 1 <= len ->
    (gz_have g <> 0 \/ gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR) ->
    gets skipfuel fetch len g = ZIface.sbind
      (if len-1 =? 0 then ZIface.sret ([],g) else loop (Z.to_nat (len-1)) fetch (len-1) [] g)
      (fun '(bytes,g') => if (length bytes =? 0)%nat && (1 <? len)
        then ZIface.sret (None,g') else ZIface.sret (Some (bytes ++ [0]),g')).
  Proof.
    intros mode again skip capacity allowed.
    assert (positive : (len <? 1) = false) by (apply Z.ltb_ge; lia).
    unfold GzGetsM.gzgets_m. rewrite positive, mode, again, !Z.eqb_refl.
    cbn [negb]. rewrite Bool.andb_true_r.
    assert (gate : negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR)
                     && (gz_have g =? 0) = false).
    { destruct allowed as [have|[ok|buffer]].
      - rewrite (proj2 (Z.eqb_neq _ _) have), Bool.andb_false_r. reflexivity.
      - rewrite ok, Z.eqb_refl. reflexivity.
      - rewrite buffer, Z.eqb_refl. cbn [negb]. rewrite Bool.andb_false_r. reflexivity. }
    rewrite gate. unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd].
    rewrite skip, Z.eqb_refl. reflexivity.
  Qed.

  Theorem buffered skipfuel fetch len g s :
    gz_mode g = GZ_READ -> gz_again g = 0 -> gz_skip g = 0 ->
    0 < gz_have g -> 1 < len -> GzReadM.gz_rhinv g ->
    (len-1 <= gz_have g \/ In 10 (chunk g (len-1))) ->
    let bytes := line (chunk g (len-1)) in
    gets skipfuel fetch len g s =
      Prog.MRet ((Some (bytes ++ [0]), GzGetsM.gz_x_consume (Z.of_nat (length bytes)) g),s).
  Proof.
    intros mode again skip have capacity valid stop. cbv zeta.
    rewrite enter by first [assumption|lia|left; lia].
    assert (space : (len-1 =? 0) = false) by (apply Z.eqb_neq; lia).
    rewrite space. destruct (Z.to_nat (len-1)) as [|fuel] eqn:count; [lia|].
    unfold ZIface.sbind. rewrite buffered_loop by first [assumption|lia].
    cbn [Prog.mbind fst snd app].
    pose proof (chunk_length g (len-1) valid have ltac:(lia)) as size.
    destruct (chunk g (len-1)) as [|b rest]; [cbn in size; lia|]. reflexivity.
  Qed.

  Theorem one skipfuel fetch g s :
    gz_mode g = GZ_READ -> gz_again g = 0 -> gz_skip g = 0 ->
    (gz_have g <> 0 \/ gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR) ->
    gets skipfuel fetch 1 g s = Prog.MRet ((Some [0],g),s).
  Proof. intros. rewrite enter by first [assumption|lia]. reflexivity. Qed.
End Gets.
