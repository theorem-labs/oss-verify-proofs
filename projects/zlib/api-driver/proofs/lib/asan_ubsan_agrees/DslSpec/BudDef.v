(*         (C, the arm budget;                    ): the budget predicate, model level, over any pointer type.
   Every live def stream has strstart - block_start + lookahead <= 8192 * n + 2^16, n = the arm frames run so far in
   this repeat: 8192 = SC_IN, the most one push feeds; 2^16 = C''s level-0 window floor (ZdCpTopU.cprime_deflate_ok).
   [bud_pre]: at an arm's entry (d_steps already counts this frame: one frame of headroom); [bud_post]: after it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState.
(*                  , A LABELLED TRIAL EDITION (the dsk_blk carrier;             's form of       ,             's word
   B2): [bud_pre] and [bud_post] gain ONE separate conjunct, LAST: [BlkDef.dblk d] (every live def stream has
   ZdRdiBlkDefU.dsk_blk). [dbud]'s body, [dbud_mono] and [dbud_eqh] are untouched. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BlkDef.
Open Scope Z_scope.

Definition BUD_W : Z := 8192.
Definition BUD_F : Z := 65536.

Section BudDef.
  Context {ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

  (** every live def stream's span plus lookahead is at most [B] *)
  Definition dbud (B : Z) (d : DS) : Prop :=
    forall i z ds, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      ds_strstart ds - ds_block_start ds + ds_lookahead ds <= B.

  Definition bud_pre (d : DS) : Prop := 1 <= d_steps d /\ dbud (BUD_W * (d_steps d - 1) + BUD_F) d /\ dblk d.
  Definition bud_post (d : DS) : Prop := dbud (BUD_W * d_steps d + BUD_F) d /\ dblk d.

  Lemma dbud_mono : forall B B' d, dbud B d -> B <= B' -> dbud B' d.
  Proof. intros B B' d H Hle i z ds E. specialize (H i z ds E). lia. Qed.

  (** the budget reads the handle table only *)
  Lemma dbud_eqh : forall B d d', dbud B d -> d_h d' = d_h d -> dbud B d'.
  Proof. intros B d d' H E i z ds Hs. rewrite E in Hs. exact (H i z ds Hs). Qed.
End BudDef.
