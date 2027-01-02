(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
Import ListNotations.
Local Open Scope Z_scope.

Definition digest_word32SAU (bs : list Z) (p : Z) : Z :=
  Driver.le32 [znth bs p; znth bs (p+1); znth bs (p+2); znth bs (p+3)].

Section Read32.
Context {St ptr T H : Type}.

Lemma digest_read32SAU (d : dstate ptr T H) (st : St) :
  4 <= d_fe d - d_pc d ->
  @dsl_u32 St ptr T H d st =
  mret (digest_word32SAU (d_prog d) (d_pc d), sd_pc d (d_pc d + 4)) st.
Proof.
  intros room.
  assert (one : forall (e : dstate ptr T H) (s0 : St),
    d_pc e < d_fe e ->
    @dsl_u8 St ptr T H e s0 =
    mret (znth (d_prog e) (d_pc e), sd_pc e (d_pc e + 1)) s0).
  { intros e s0 bound. unfold dsl_u8, pureD.
    rewrite (proj2 (Z.leb_gt _ _) bound). reflexivity. }
  cbv beta iota zeta delta [dsl_u32 dsl_u16 bindD mbind DslPrimD.ret retD fst snd].
  do 4 (rewrite one by (cbn [d_pc d_fe sd_pc]; lia);
        cbv beta iota zeta delta [mret ITree.ebind ITree.bind fst snd]).
  assert (decode : forall bs p, digest_word32SAU bs p =
      znth bs p + 256 * znth bs (p+1) + 65536 * (znth bs (p+2) + 256 * znth bs (p+3))).
  { intros bs p. change (znth bs p + znth bs (p+1) * 256 + znth bs (p+2) * 65536 +
                         znth bs (p+3) * 16777216 =
                         znth bs p + 256 * znth bs (p+1) + 65536 * (znth bs (p+2) + 256 * znth bs (p+3))). ring. }
  rewrite decode.
  replace (d_pc d + 4) with (d_pc d + 1 + 1 + 1 + 1) by lia.
  replace (d_pc d + 3) with (d_pc d + 1 + 1 + 1) by lia.
  replace (d_pc d + 2) with (d_pc d + 1 + 1) by lia.
  reflexivity.
Qed.
End Read32.
