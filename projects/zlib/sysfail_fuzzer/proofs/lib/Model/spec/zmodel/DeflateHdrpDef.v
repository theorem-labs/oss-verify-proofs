(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader.
Local Open Scope Z_scope.



Fixpoint hstrlen (l : list Z) : nat :=
  match l with nil => O | c :: r => if c =? 0 then O else S (hstrlen r) end.



Definition hstr_ok (o : option (list Z)) (gzindex : Z) : Prop :=
  match o with Some l => 0 <= gzindex <= Z.of_nat (hstrlen l) | None => gzindex = 0 end.

Definition HDRP (gzh : gz_header) (ds : deflate_state) : Prop :=
   
  (ds_status ds = GZIP_STATE \/ ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE \/ ds_status ds = COMMENT_STATE
   \/ ds_status ds = HCRC_STATE -> ds_wrap ds = 2)
   
  /\ (ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE \/ ds_status ds = COMMENT_STATE \/ ds_status ds = HCRC_STATE
      -> ds_gzhead ds <> 0)
   
  /\ (ds_status ds = EXTRA_STATE ->
      match gzh_extra gzh with
      | Some _ => 0 <= ds_gzindex ds <= Z.land (gzh_extra_len gzh) 65535
      | None => ds_gzindex ds = 0    
      end)
  /\ (ds_status ds = NAME_STATE -> hstr_ok (gzh_name gzh) (ds_gzindex ds))
  /\ (ds_status ds = COMMENT_STATE -> hstr_ok (gzh_comment gzh) (ds_gzindex ds)).

 
Lemma HDRP_init : forall gzh ds, ds_status ds = INIT_STATE -> HDRP gzh ds.
Proof.
  intros gzh ds E. unfold HDRP. rewrite E.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE.
  repeat split; intros H; repeat destruct H as [H|H]; discriminate H.
Qed.

Lemma HDRP_gzip : forall gzh ds, ds_status ds = GZIP_STATE -> ds_wrap ds = 2 -> HDRP gzh ds.
Proof.
  intros gzh ds E W. unfold HDRP. rewrite E.
  unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE.
  split; [intros _; exact W|]. repeat split; intros H; repeat destruct H as [H|H]; discriminate H.
Qed.
