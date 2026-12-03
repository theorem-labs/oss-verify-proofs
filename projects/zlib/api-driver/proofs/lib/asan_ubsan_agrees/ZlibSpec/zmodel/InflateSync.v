(* [comment removed for export] *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Fixpoint syncsearch_loop (buf : list Z) (got next : Z) : Z * Z :=
  match buf with
  | [] => (got, next)
  | b :: rest =>
      if Z.ltb got 4 then
        let got := if Z.eqb b (if Z.ltb got 2 then 0 else 255) then got + 1
                   else if negb (Z.eqb b 0) then 0
                   else 4 - got in
        syncsearch_loop rest got (next + 1)
      else (got, next)
  end.

(* [comment removed for export] *)
Definition syncsearch (have : Z) (buf : list Z) : Z * Z := syncsearch_loop buf have 0.

(* [comment removed for export] *)
Fixpoint sync_drain (fuel : nat) (s : inflate_state) (acc : list Z) : inflate_state * list Z :=
  match fuel with
  | O => (s, acc)
  | S f =>
      if Z.leb 8 (is_bits s) then
        let b := Z.land (is_hold s) 255 in
        let s := iset_hold s (Z.shiftr (is_hold s) 8) in
        let s := iset_bits s (is_bits s - 8) in
        sync_drain f s (acc ++ [b])
      else (s, acc)
  end.

Section WithVariant.
  Variable iv : ivariant.

  (* [comment removed for export] *)
  Definition inflateSync_m (s : inflate_state) (zc : ZCall) : inflate_state * ZRet :=
    let z := zc_strm zc in
    let input := zc_input zc in
    if inflateStateCheck s then (s, mkZRet 0 [] z Z_STREAM_ERROR)
    else if Z.eqb (zlength input) 0 && Z.ltb (is_bits s) 8 then (s, mkZRet 0 [] z Z_BUF_ERROR)
    else
      (* [comment removed for export] *)
      let s :=
        if negb (Z.eqb (is_mode s) SYNC) then
          let s := iset_mode s SYNC in
          let k := Z.land (is_bits s) 7 in
          let s := iset_hold s (Z.shiftr (is_hold s) k) in
          let s := iset_bits s (is_bits s - k) in
          let '(s, buf) := sync_drain (S (Z.to_nat (Z.shiftr (is_bits s) 3))) s [] in
          let s := iset_have s 0 in
          let '(got, _) := syncsearch (is_have s) buf in
          iset_have s got
        else s in
      (* [comment removed for export] *)
      let '(got, len) := syncsearch (is_have s) input in
      let s := iset_have s got in
      let z := zs_set_total_in (wrap64 (zs_total_in z + len)) z in
      (* [comment removed for export] *)
      if negb (Z.eqb (is_have s) 4) then (s, mkZRet len [] z Z_DATA_ERROR)
      else
        let s := if Z.eqb (is_flags s) (-1) then iset_wrap s 0
                 else iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)) in
        let flags := is_flags s in
        let in_ := zs_total_in z in
        let out := zs_total_out z in
        let '(s, z, _) := inflateReset iv s z in
        let z := zs_set_total_in in_ (zs_set_total_out out z) in
        let s := iset_flags s flags in
        (* iv_16 (15u, upstream 8179479c): a window size never seen in a header becomes 15. Its window free is not
           modelled: under WCL (wbits = 0 -> no window) there is no window to free *)
        let s := if iv_16 iv then (if Z.eqb (is_wbits s) 0 then iset_wbits s 15 else s) else s in
        let s := iset_mode s TYPE in
        (s, mkZRet len [] z Z_OK).
End WithVariant.

Local Open Scope sm_scope.

(** * zlib 1.4's inflateReset (inflate.c l.125-141;                        , the text of compress's Z/Inflate.v
    inflateReset): if wbits differs from the requested reqbits, free the window and restore wbits; restore wrap from
    reqwrap; then Inflate.inflateReset (the pure one).  NAMES, for texts                     's Z: Z's hooked
    [inflateReset] is [inflateResetH] here; Z's [inflateReset_tail] is the pure [Inflate.inflateReset] (1.3.1's whole
    reset), which keeps its name for its ~70 citers.  It lives in this text, not in Inflate.v, to keep the rebuild cone
    small (2109 texts here, 3199 for Inflate.v).  The driver's own inflateReset() calls are this one: OP_INF_RESET
    ([inflateResetH_m]) and inflateSync ([V14.inflateSync_m]).  inflateReset2's call stays the pure one: there wbits =
    reqbits, so nothing is freed ([inflateResetH_noop]). *)
Section ResetH.
  Variable iv : ivariant.
  Context {St : Type}.
  Variable hooks : zhooks St.

  Definition inflateResetH (s : inflate_state) (z : zstrm) : SM St (inflate_state * zstrm * Z) :=
    if inflateStateCheck s then sret (s, z, Z_STREAM_ERROR)
    else
      do s <- (if negb (is_wbits s =? is_reqbits s) then
                 do s <- (match is_window_blk s with
                          | Some b => zfree hooks b ;; sret (iset_window (iset_window_blk s None) (arr_make 0 0))
                          | None => sret s
                          end) ;
                 sret (iset_wbits s (is_reqbits s))
               else sret s) ;
      let s := iset_wrap s (is_reqwrap s) in
      sret (inflateReset iv s z).

  Lemma inflateResetH_noop : forall s z, inflateStateCheck s = false -> is_wbits s = is_reqbits s ->
    inflateResetH s z = sret (inflateReset iv (iset_wrap s (is_reqwrap s)) z).
  Proof. intros s z C E. unfold inflateResetH. rewrite C, E, Z.eqb_refl. reflexivity. Qed.
End ResetH.

(** the driver's OP_INF_RESET (which = 0) at the reference variant, as InflateApi2.inflateReset2_m; InflateApi2's
    [inflateReset_m] is the 1.3.1 form (no free), kept for its citers *)
Definition inflateResetH_m {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm)
  : SM St (inflate_state * zstrm * Z) :=
  inflateResetH ivar_ref hooks s z.

(** * zlib 1.4 inflateSync (                       ):           's text over compress's Z model, the frozen IsyA
    model (                                                              , md5                                 ),
    WHOLE, in this module, so a text               can `Import InflateSync.V14` and find every name.  ONE edit:
    compress's hooked [inflateReset] is this tree's [inflateResetH] (above).  Its notes, from            
    - the reset is the 1.4 one (monadic): it frees the window and restores wbits when wbits <> reqbits, restores wrap
      from reqwrap, and zeroes data_type (inflateResetKeep);
    - the wrap mask (flags = -1 -> 0, else wrap & ~4) runs AFTER the reset, on the restored wrap;
    - NEW in 1.4: when wbits = 0 (no header ever gave a window size) the window is freed and wbits becomes 15.
    The 1.3.1 [inflateSync_m] above stays for its citers; the driver's OP_INF_SYNC is [V14.inflateSync_m]. *)
Module V14.
Local Open Scope sm_scope.

(** syncsearch (inflate.c l.1254-1272): got counts the 0 0 ff ff pattern found so far *)
Fixpoint syncsearch_loop (buf : list Z) (got next : Z) : Z * Z :=
  match buf with
  | [] => (got, next)
  | b :: rest =>
      if Z.ltb got 4 then
        let got := if Z.eqb b (if Z.ltb got 2 then 0 else 255) then got + 1
                   else if negb (Z.eqb b 0) then 0
                   else 4 - got in
        syncsearch_loop rest got (next + 1)
      else (got, next)
  end.

Definition syncsearch (have : Z) (buf : list Z) : Z * Z := syncsearch_loop buf have 0.

(** the first-time drain of whole bytes from the bit buffer into buf (inflate.c l.1292-1296) *)
Fixpoint sync_drain (fuel : nat) (s : inflate_state) (acc : list Z) : inflate_state * list Z :=
  match fuel with
  | O => (s, acc)
  | S f =>
      if Z.leb 8 (is_bits s) then
        let b := Z.land (is_hold s) 255 in
        let s := iset_hold s (Z.shiftr (is_hold s) 8) in
        let s := iset_bits s (is_bits s - 8) in
        sync_drain f s (acc ++ [b])
      else (s, acc)
  end.

(** the "first time" step (mode <> SYNC): go to SYNC, drop the partial byte, drain, search the drained bytes *)
Definition sync_enter (s : inflate_state) : inflate_state :=
  if negb (Z.eqb (is_mode s) SYNC) then
    let s := iset_mode s SYNC in
    let k := Z.land (is_bits s) 7 in
    let s := iset_hold s (Z.shiftr (is_hold s) k) in
    let s := iset_bits s (is_bits s - k) in
    let '(s, buf) := sync_drain (S (Z.to_nat (Z.shiftr (is_bits s) 3))) s [] in
    let s := iset_have s 0 in
    let '(got, _) := syncsearch (is_have s) buf in
    iset_have s got
  else s.

Section WithVariant.
  Variable iv : ivariant.

  Section WithHooks.
    Context {St : Type}.
    Variable hooks : zhooks St.

    (** zlib 1.4 inflateSync *)
    Definition inflateSync_m (s : inflate_state) (zc : ZCall) : SM St (inflate_state * ZRet) :=
      let z := zc_strm zc in
      let input := zc_input zc in
      if inflateStateCheck s then sret (s, mkZRet 0 [] z Z_STREAM_ERROR)
      else if Z.eqb (zlength input) 0 && Z.ltb (is_bits s) 8 then sret (s, mkZRet 0 [] z Z_BUF_ERROR)
      else
        let s := sync_enter s in
        let '(got, len) := syncsearch (is_have s) input in
        let s := iset_have s got in
        let z := zs_set_total_in (wrap64 (zs_total_in z + len)) z in
        if negb (Z.eqb (is_have s) 4) then sret (s, mkZRet len [] z Z_DATA_ERROR)
        else
          let flags := is_flags s in
          let in_ := zs_total_in z in
          let out := zs_total_out z in
          do r <- inflateResetH iv hooks s z ;
          let '(s, z, _) := r in
          let z := zs_set_total_in in_ (zs_set_total_out out z) in
          let s := iset_flags s flags in
          let s := if Z.eqb flags (-1) then iset_wrap s 0 else iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)) in
          do s <- (if Z.eqb (is_wbits s) 0 then
                     do s <- (match is_window_blk s with
                              | Some b => zfree hooks b ;; sret (iset_window (iset_window_blk s None) (arr_make 0 0))
                              | None => sret s
                              end) ;
                     sret (iset_wbits s 15)
                   else sret s) ;
          let s := iset_mode s TYPE in
          sret (s, mkZRet len [] z Z_OK).
  End WithHooks.
End WithVariant.
End V14.
