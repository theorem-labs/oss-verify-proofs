(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadM GzGetsM ZHooksS SysState.
Import ListNotations.
Local Open Scope Z_scope.

Definition initialized g : Prop :=
  gz_mode g = GZ_READ /\ gz_again g = 0 /\ gz_skip g = 0 /\
  0 < gz_size g /\ 0 <= gz_have g < 2 * gz_size g /\
  (gz_how g <> LOOK \/ 0 < gz_have g).

Definition pushed c g :=
  if gz_have g =? 0 then GzRdOpsM.gz_push_empty c g
  else GzRdOpsM.gz_push c (if gz_next g =? 0 then GzRdOpsM.gz_slide g else g).

Definition result c g := if c <? 0 then (-1,g) else (c,pushed c g).

Theorem buffered message clear look decompress {G} (hooks : ZHooksS.gzhooks G) sf ff c g s :
  initialized g ->
  GzRdOpsM.gzungetc_m message clear look decompress hooks sf ff c g s = Prog.MRet (result c g,s).
Proof.
  intros (mode & again & skip & size & room & present).
  assert (available : (gz_how g =? LOOK) && (gz_have g =? 0) = false).
  { destruct present as [active|positive].
    - rewrite (proj2 (Z.eqb_neq _ _) active). reflexivity.
    - rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)), Bool.andb_false_r. reflexivity. }
  assert (allocated : (gz_size g =? 0) = false) by (apply Z.eqb_neq; lia).
  assert (space : (gz_have g =? 2 * gz_size g) = false) by (apply Z.eqb_neq; lia).
  unfold GzRdOpsM.gzungetc_m. rewrite mode, Z.eqb_refl, available.
  cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite allocated, Bool.andb_false_r. unfold GzRdOpsM.gz_again_clear. rewrite again, Z.eqb_refl.
  cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd]. rewrite skip, Z.eqb_refl.
  cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  unfold result, pushed. destruct (c <? 0); [reflexivity|].
  destruct (gz_have g =? 0); [reflexivity|now rewrite space].
Qed.

Lemma fields c g :
  gz_have (pushed c g) = gz_have g + 1 /\
  gz_next (pushed c g) = (if gz_have g =? 0 then 2*gz_size g
    else if gz_next g =? 0 then 2*gz_size g-gz_have g else gz_next g)-1 /\
  gz_pos (pushed c g) = SysState.s64 (gz_pos g-1) /\
  gz_past (pushed c g) = 0 /\ gz_err (pushed c g) = gz_err g.
Proof.
  unfold pushed. destruct (Z.eqb_spec (gz_have g) 0) as [empty|positive].
  - rewrite empty. repeat split; reflexivity.
  - destruct (gz_next g =? 0); repeat split; reflexivity.
Qed.

Local Lemma skip_prefix (n : nat) (prefix tail : list Z) :
  n = length prefix -> skipn n (prefix ++ tail) = tail.
Proof. intros ->. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Local Lemma push_bytes c g id out :
  gz_out g = Some (id,out) -> 0 < gz_next g <= Z.of_nat (length out) -> 0 <= gz_have g ->
  GzGetsM.gz_x_avail (GzRdOpsM.gz_push c g) = c mod 256 :: GzGetsM.gz_x_avail g.
Proof.
  intros output next have. unfold GzGetsM.gz_x_avail, GzRdOpsM.gz_push, GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out.
  cbn [gz_set_x gz_set_out gz_set_past gz_have gz_out gz_next]. rewrite output.
  change (firstn (Z.to_nat (gz_have g+1)) (skipn (Z.to_nat (gz_next g-1))
    (firstn (Z.to_nat (gz_next g-1)) out ++ c mod 256 :: skipn (S (Z.to_nat (gz_next g-1))) out)) =
    c mod 256 :: firstn (Z.to_nat (gz_have g)) (skipn (Z.to_nat (gz_next g)) out)).
  rewrite skip_prefix by (rewrite length_firstn; lia).
  replace (Z.to_nat (gz_have g+1)) with (S (Z.to_nat (gz_have g))) by lia.
  replace (S (Z.to_nat (gz_next g-1))) with (Z.to_nat (gz_next g)) by lia. reflexivity.
Qed.

Theorem bytes c g : initialized g -> GzReadM.gz_rhinv g ->
  GzGetsM.gz_x_avail (pushed c g) = c mod 256 :: GzGetsM.gz_x_avail g.
Proof.
  intros (_ & _ & _ & allocated & room & _) (_ & _ & storage & _ & extent & _).
  destruct storage as [(zero & _)|(size & bi & inp & bo & out & _ & _ & output & width)]; [lia|].
  unfold pushed. destruct (Z.eqb_spec (gz_have g) 0) as [empty|positive].
  - unfold GzGetsM.gz_x_avail, GzRdOpsM.gz_push_empty, GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out.
    cbn [gz_set_x gz_set_out gz_set_past gz_have gz_out gz_next]. rewrite output, empty.
    change (firstn 1 (skipn (Z.to_nat (2*gz_size g-1))
      (firstn (Z.to_nat (2*gz_size g-1)) out ++ c mod 256 :: skipn (S (Z.to_nat (2*gz_size g-1))) out)) = [c mod 256]).
    rewrite skip_prefix by (rewrite length_firstn; lia). reflexivity.
  - specialize (extent ltac:(lia)). destruct (Z.eqb_spec (gz_next g) 0) as [front|next].
    + set (prefix := firstn (Z.to_nat (2*gz_size g-gz_have g)) out).
      set (rest := firstn (Z.to_nat (gz_have g)) out).
      assert (count : Z.of_nat (length prefix) = 2*gz_size g-gz_have g)
        by (unfold prefix; rewrite length_firstn; lia).
      assert (moved : gz_out (GzRdOpsM.gz_slide g) = Some (bo,prefix ++ rest)).
      { unfold GzRdOpsM.gz_slide, GzRdOpsM.gz_map_out. cbn [gz_set_x gz_set_out gz_out]. now rewrite output. }
      rewrite (push_bytes c _ _ _ moved).
      * f_equal. unfold GzGetsM.gz_x_avail. rewrite moved, output, front.
        change (firstn (Z.to_nat (gz_have g)) (skipn (Z.to_nat (2*gz_size g-gz_have g)) (prefix ++ rest)) = rest).
        rewrite skip_prefix by lia. unfold rest. rewrite firstn_firstn, Nat.min_id. reflexivity.
      * change (0 < 2*gz_size g-gz_have g <= Z.of_nat (length (prefix ++ rest))). rewrite length_app. lia.
      * change (0 <= gz_have g). lia.
    + apply (push_bytes c g bo out output); lia.
Qed.
