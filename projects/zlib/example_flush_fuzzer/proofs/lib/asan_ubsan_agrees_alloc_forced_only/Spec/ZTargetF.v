(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import String Ascii ZArith Bool List Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZTarget ZApiC ZApiF ZHarnessF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TargetF.
Context {M : Type -> Type} {ptr : Type}.
Variable ops : target_ops M ptr.
Variable za : zapiF.

Local Notation "x <- m ;; k" := (bind ops m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind ops m (fun _ => k)) (at level 61, right associativity).

Definition opt_none {A : Type} (o : option A) : bool := match o with None => true | Some _ => false end.

(* deflateInit2_: state, window, prev, head, pending_buf; on a failed one, deflateEnd frees what was got. *)
Definition deflate_initF : M (option (ptr * ptr * ptr * ptr * ptr)) :=
  s <- lib_malloc ops (zf_dstate za) ;;
  match s with
  | None => ret ops None
  | Some sp =>
      w <- lib_malloc ops (zf_dwin za) ;;
      p <- lib_malloc ops (zf_dprev za) ;;
      h <- lib_malloc ops (zf_dhead za) ;;
      b <- lib_malloc ops (zf_dpend za) ;;
      match w, p, h, b with
      | Some wp, Some pp, Some hp, Some bp => ret ops (Some (sp, wp, pp, hp, bp))
      | _, _, _, _ =>
          lib_free ops b ;;; lib_free ops h ;;; lib_free ops p ;;; lib_free ops w ;;;
          lib_free ops (Some sp) ;;;
          ret ops None
      end
  end.

(* deflateEnd: pending_buf, head, prev, window, then the state; it frees whatever its rc. *)
Definition deflate_endF (blk : ptr * ptr * ptr * ptr * ptr) : M unit :=
  let '(sp, wp, pp, hp, bp) := blk in
  lib_free ops (Some bp) ;;; lib_free ops (Some hp) ;;; lib_free ops (Some pp) ;;; lib_free ops (Some wp) ;;;
  lib_free ops (Some sp).

(* test_flush (compr, &comprLen) over the data d8 and comprLen cl.  Returns comprLen after the call and the compr
   buffer, as test_flush_pure does. *)
Definition test_flushM (d8 : list Z) (cl : Z) : M (Z * list Z) :=
  r <- deflate_initF ;;
  match r with
  | None => out_stderr ops (msg_err N_deflateInit Z_MEM_ERROR) ;;; ret ops (cl, zrepeat 0 cl)
  | Some blk =>
      let n := zlength d8 in
      let ds0 := df_init za in
      let '(ds1, _, ao1, bs1, rc1) := df_deflate za d8 ds0 3 cl Z_FULL_FLUSH in
      let buf1 := zstore (zrepeat 0 cl) (df_total_out za ds0) bs1 in
      if negb (rc1 =? Z_OK) then out_stderr ops (msg_err NF_deflate1 rc1) ;;; ret ops (cl, buf1)
      else
        let buf1' := zstore buf1 3 [(znth buf1 3 + 1) mod 256] in
        let '(ds2, _, _, bs2, rc2) := df_deflate za d8 ds1 (n - 3) ao1 Z_FINISH in
        let buf2 := zstore buf1' (df_total_out za ds1) bs2 in
        if negb (rc2 =? Z_STREAM_END) && negb (rc2 =? Z_OK) then out_stderr ops (msg_err NF_deflate2 rc2) ;;; ret ops (cl, buf2)
        else
          deflate_endF blk ;;;
          let re := df_end za ds2 in
          if negb (re =? Z_OK) then out_stderr ops (msg_err NF_deflateEnd re) ;;; ret ops (cl, buf2)
          else ret ops (df_total_out za ds2, buf2)
  end.

(* test_sync (compr, comprLen, uncompr, uncomprLen) over the compr buffer comp. *)
Definition test_syncM (comp : list Z) (clen ulen : Z) : M unit :=
  s <- lib_malloc ops (zf_isize za) ;;
  match s with
  | None => out_stderr ops (msg_err N_inflateInit Z_MEM_ERROR)
  | Some sp =>
      let is0 := if_init za in
      let wants1 := if_wants_window za comp is0 2 ulen Z_NO_FLUSH in
      r1 <- (if wants1 then lib_malloc ops (zf_wsize za) else ret ops None) ;;
      let ok1 := if wants1 then negb (opt_none r1) else true in
      let '(is1, _, ao1, _, rc1) := if_inflate za comp is0 2 ulen ok1 Z_NO_FLUSH in
      if negb (rc1 =? Z_OK) then out_stderr ops (msg_err NF_inflate rc1)
      else
        let '(is2, ai2, rc2) := if_sync za comp is1 (clen - 2) in
        if negb (rc2 =? Z_OK) then out_stderr ops (msg_err NF_inflateSync rc2)
        else
          let wants2 := if_wants_window za comp is2 ai2 ao1 Z_FINISH && opt_none r1 in
          r2 <- (if wants2 then lib_malloc ops (zf_wsize za) else ret ops None) ;;
          let w := if wants2 then r2 else r1 in
          let ok2 := if wants2 then negb (opt_none r2) else true in
          let '(is3, _, _, _, rc3) := if_inflate za comp is2 ai2 ao1 ok2 Z_FINISH in
          if negb (rc3 =? Z_DATA_ERROR) && negb (rc3 =? Z_STREAM_END) then out_stderr_fw ops MSGF_SHOULD
          else
            lib_free ops w ;;; lib_free ops (Some sp) ;;;
            let re := if_end za is3 in
            if re =? Z_OK then ret ops tt else out_stderr ops (msg_err NF_inflateEnd re)
  end.

Definition fuzz_oneF (d : list Z) : M Z :=
  let size := zlength d in
  if (size <? ZF_MIN) || (ZF_MAX <? size) then ret ops 0
  else
    let d8 := norm8 d in
    let cl := CLENF za size in
    c <- lib_malloc ops cl ;;
    u <- lib_malloc ops size ;;
    match c, u with
    | Some cp, Some up =>
        r <- test_flushM d8 cl ;;
        let '(clen, comp) := r in
        test_syncM comp clen size ;;;
        lib_free ops (Some cp) ;;; lib_free ops (Some up) ;;;
        ret ops 0
    | _, _ =>
        lib_free ops c ;;; lib_free ops u ;;;
        ret ops 0
    end.

Fixpoint run_callsF (d : list Z) (n : nat) (rc : Z) : M Z :=
  match n with
  | O => ret ops rc
  | S n' =>
      rc' <- fuzz_oneF d ;;
      out_stdout ops (Zdecimal rc' ++ [10]) ;;;
      run_callsF d n' rc'
  end.

Definition target_runF (d : list Z) (cfg : list Z) : M Z :=
  let c := match cfg with [] => 0 | b :: _ => b end in
  let calls := Z.to_nat (Z.land c 3 + 1) in
  let plen := zlength d in
  a <- (if plen =? 0 then ret ops (Some None)
        else r <- lib_malloc ops plen ;;
             ret ops (match r with None => None | Some p => Some (Some p) end)) ;;
  match a with
  | None => ret ops 2
  | Some owned =>
      rc <- run_callsF d calls 0 ;;
      lib_free ops owned ;;;
      ret ops (if rc =? 0 then 0 else 1)
  end.

End TargetF.

Module ZRunF.
Import ZRun.
Definition target_eventsF (za : zapiF) (cfg payload : list Z) (oracle : list bool) : list tevent :=
  let '(evs, r) := run_tree (target_runF tree_ops za payload cfg) oracle 0%nat [] in
  evs ++ match r with Some rc => [TReturn rc] | None => [] end.
End ZRunF.
