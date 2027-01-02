(** * I6P.ItCwDef — the CODES fact of an inflate_table run, as a loop predicate (s1,             , 2026-11-12)

    zlib 1.4's inflate_table leaves base / extra NULL for CODES (inftrees.c: `case CODES: match = 20;`), so the walk
    of the 1.4 image needs to know that a CODES step never reads them: every visited symbol is below 19, and the
    `work[sym] + 1 < match` arm is the one taken.  [it_loop_cw k x st] says so for the first k visited states of
    the model's loop; it follows the shape of ItableModel.it_loop_ok.  Proved in I6P/ItCw.v, consumed by
    P_It5.main_loop_s / trip_s. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees ItableModel.
Local Open Scope Z_scope.

Fixpoint it_loop_cw (k : nat) (x : ItCtx) (st : ItSt) : Prop :=
  match k with
  | O => True
  | S k' => arr_get (t_work st) (t_sym st) + 1 < 20 /\
            match it_step x st with ItCont st' => it_loop_cw k' x st' | _ => True end
  end.

(** s1 2026-11-12 (tree p12; the model keeps lext[29] = 203, the 1.4 image has 71): the READ RANGE of a LENS run.
    Every visited symbol is below 286, so the walk reads lbase / lext only at entries 0 .. 28 (symbols 257 .. 285),
    where the image and the model agree (Base.lext_f_model).  Proved in I6P/ItCw.v ([lens_lw]) for a call with
    codes <= 286 (inflate's TABLE arm rejects nlen > 286); consumed by P_It5.main_loop_s / trip_s. *)
Fixpoint it_loop_lw (k : nat) (x : ItCtx) (st : ItSt) : Prop :=
  match k with
  | O => True
  | S k' => arr_get (t_work st) (t_sym st) < 286 /\
            match it_step x st with ItCont st' => it_loop_lw k' x st' | _ => True end
  end.
