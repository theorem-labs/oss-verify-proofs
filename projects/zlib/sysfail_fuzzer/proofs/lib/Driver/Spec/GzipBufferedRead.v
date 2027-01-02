(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzErrorS StrError SysState ZHooksS.
Import ListNotations.
Open Scope Z_scope.

Definition bytes (g : gzst) (n : Z) : list Z :=
  match gz_out g with
  | Some (_,out) => firstn (Z.to_nat n) (skipn (Z.to_nat (gz_next g)) out)
  | None => []
  end.

Definition consumed g n :=
  GzReadM.gz_set_xfer (gz_have g-n) (gz_next g+n) (SysState.s64 (gz_pos g+n)) (gz_skip g) g.

Lemma bytes_length g n : GzReadM.gz_rhinv g -> 0 < n <= gz_have g ->
  Z.of_nat (length (bytes g n)) = n.
Proof.
  intros (_ & _ & storage & have & space & _) count.
  destruct (space ltac:(lia)) as (offset & bound).
  destruct storage as [(zero & _)|(positive & bi & input & bo & output & _ & _ & out & size)]; [lia|].
  unfold bytes. rewrite out,firstn_length,skipn_length. rewrite Nat.min_l by lia. lia.
Qed.

Lemma full_turn message fail look decomp {G} (hk:ZHooksS.gzhooks G) fuel ff n acc g :
  0<n<=gz_have g -> n<=4294967295 ->
  GzReadM.gz_read_loop message fail look decomp hk (S fuel) ff n acc g =
    ZIface.sret (acc++bytes g n,consumed g n).
Proof.
  intros range width. cbn [GzReadM.gz_read_loop]. rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)).
  cbn [negb]. rewrite !Z.min_l by lia. rewrite Z.sub_diag,Z.eqb_refl. reflexivity.
Qed.

Lemma read {G} (hk : ZHooksS.gzhooks G) g len fuel skip_fuel fetch_fuel inflate_fuel s :
  GzReadM.gz_rhinv g -> gz_skip g = 0 -> 0 < len <= gz_have g -> len <= 4294967295 ->
  GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m inflate_fuel) hk (S fuel) skip_fuel fetch_fuel len g s =
  Prog.MRet ((bytes g len, consumed g len),s).
Proof.
  intros valid skip range width.
  assert (nonzero : (len =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold GzReadM.gz_read_m. rewrite nonzero, skip, Z.eqb_refl.
  cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd]. change (0 =? -1) with false.
  rewrite full_turn by assumption. cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd app].
  rewrite (bytes_length g len valid range).
  replace (len-len) with 0 by lia. reflexivity.
Qed.
