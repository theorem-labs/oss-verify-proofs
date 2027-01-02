(*              (Part D E15 M2,           ; shape ruled by                    ,                    ): HDRP, the header
   progress of a deflate stream against the gzip header record it writes (the record its gzhead id names in the driver's
   table). deflate()'s header states read the record through gzindex: EXTRA_STATE copies
   `(extra_len & 0xffff) - gzindex` bytes from extra + gzindex (unsigned: past the buffer if gzindex is larger),
   NAME_STATE / COMMENT_STATE read name[gzindex] / comment[gzindex] up to the NUL, and every header state dereferences
   gzhead. HDRP says the progress is inside the CURRENT record and the record is there. deflate keeps it; init and reset
   make it vacuous (status INIT / GZIP); deflateSetHeader, which changes the record, keeps it because the driver resets
   first whenever a deflate ran since the last reset (the DEF_USED fact beside HDRP in the DEF slot invariant).
   lia-NEUTRAL by construction: ZIface / DeflateState / GzHeader only, no tactic hook, no Opaque. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader.
Local Open Scope Z_scope.

(** the bytes of a header string before its first NUL (the record's lists carry no NUL; a NUL inside one ends it,
    as zlib's loop does) *)
Fixpoint hstrlen (l : list Z) : nat :=
  match l with nil => O | c :: r => if c =? 0 then O else S (hstrlen r) end.

(** the progress gzindex may have in a header string: at most its NUL-free prefix (the next read is then the NUL or
    a byte before it). An absent field is passed with gzindex untouched, and the next state reads it: 0 then *)
Definition hstr_ok (o : option (list Z)) (gzindex : Z) : Prop :=
  match o with Some l => 0 <= gzindex <= Z.of_nat (hstrlen l) | None => gzindex = 0 end.

Definition HDRP (gzh : gz_header) (ds : deflate_state) : Prop :=
  (* the gzip states belong to a gzip stream *)
  (ds_status ds = GZIP_STATE \/ ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE \/ ds_status ds = COMMENT_STATE
   \/ ds_status ds = HCRC_STATE -> ds_wrap ds = 2)
  (* the record's states have a record *)
  /\ (ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE \/ ds_status ds = COMMENT_STATE \/ ds_status ds = HCRC_STATE
      -> ds_gzhead ds <> 0)
  (* the progress is inside the current record's field *)
  /\ (ds_status ds = EXTRA_STATE ->
      match gzh_extra gzh with
      | Some _ => 0 <= ds_gzindex ds <= Z.land (gzh_extra_len gzh) 65535
      | None => ds_gzindex ds = 0   (* the state passes it to NAME_STATE untouched *)
      end)
  /\ (ds_status ds = NAME_STATE -> hstr_ok (gzh_name gzh) (ds_gzindex ds))
  /\ (ds_status ds = COMMENT_STATE -> hstr_ok (gzh_comment gzh) (ds_gzindex ds)).

(** outside the gzip states HDRP holds of any record (init, reset, deflateSetHeader at INIT) *)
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
